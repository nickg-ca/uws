/*
 * Multi-threaded TLS 1.3 + HTTP/1.1 benchmarker (OpenSSL 3.5+ / pthreads).
 * Supports cold handshakes, TLS 1.3 psk_dhe_ke session resumption, and warm
 * HTTP/1.1 keep-alive with exact Content-Length framing and latency percentiles.
 *
 * Build: gcc -O3 -pthread tls_bench.c -lssl -lcrypto -o tls_bench
 */
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <openssl/err.h>
#include <openssl/ssl.h>
#include <pthread.h>
#include <semaphore.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

enum mode_t { MODE_KEEPALIVE = 0, MODE_COLD = 1, MODE_RESUME = 2 };

struct config {
    const char *host;
    int port;
    const char *sni;
    const char *path;
    const char *accept_enc;
    const char *group;
    const char *cipher;
    enum mode_t mode;
    int conns;
    int warmup_sec;
    int duration_sec;
};

#define MAX_SAMPLES_PER_THREAD 200000

struct thread_result {
    uint64_t ok;
    uint64_t err;
    uint64_t reused;
    uint64_t bytes;
    int body_bytes;
    char negotiated_cipher[64];
    char negotiated_group[64];
    uint32_t *lat_us;
    size_t lat_count;
};

static struct config g_cfg;
static SSL_CTX *g_ctx = NULL;
static sem_t g_hs_sem;
static pthread_barrier_t g_ready_barrier;
static atomic_int g_phase = 0; /* 0=warmup, 1=measure, 2=stop */
static atomic_int g_setup_failed = 0;
static char g_req_buf[1024];
static int g_req_len = 0;

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int tcp_connect(const char *ip, int port) {
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) return -1;
    int one = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
    struct timeval tv = { .tv_sec = 5, .tv_usec = 0 };
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof(sa));
    sa.sin_family = AF_INET;
    sa.sin_port = htons((uint16_t)port);
    if (inet_pton(AF_INET, ip, &sa.sin_addr) != 1) {
        close(fd);
        return -1;
    }
    if (connect(fd, (struct sockaddr *)&sa, sizeof(sa)) != 0) {
        close(fd);
        return -1;
    }
    return fd;
}

static int ssl_write_all(SSL *ssl, const char *buf, int len) {
    int sent = 0;
    while (sent < len) {
        int n = SSL_write(ssl, buf + sent, len - sent);
        if (n <= 0) return -1;
        sent += n;
    }
    return 0;
}

/* Read one HTTP/1.1 200 response with Content-Length; returns total wire bytes or -1. */
static int read_http_response(SSL *ssl, char *buf, size_t cap, size_t *avail, int *body_out) {
    size_t hdr_end = 0;
    for (;;) {
        if (*avail >= 4) {
            for (size_t i = 0; i + 3 < *avail; i++) {
                if (buf[i] == '\r' && buf[i+1] == '\n' && buf[i+2] == '\r' && buf[i+3] == '\n') {
                    hdr_end = i + 4;
                    break;
                }
            }
            if (hdr_end) break;
        }
        if (*avail >= cap) return -1;
        int n = SSL_read(ssl, buf + *avail, (int)(cap - *avail));
        if (n <= 0) return -1;
        *avail += (size_t)n;
    }

    if (hdr_end < 12 || memcmp(buf, "HTTP/1.1 200", 12) != 0) {
        return -1;
    }

    int content_len = -1;
    for (size_t i = 0; i + 15 < hdr_end; i++) {
        if ((i == 0 || buf[i-1] == '\n') && strncasecmp(buf + i, "content-length:", 15) == 0) {
            content_len = atoi(buf + i + 15);
            break;
        }
    }
    if (content_len < 0) return -1;
    if (body_out) *body_out = content_len;

    size_t body_have = *avail - hdr_end;
    if (body_have >= (size_t)content_len) {
        size_t consumed = hdr_end + (size_t)content_len;
        size_t rem = *avail - consumed;
        if (rem > 0) memmove(buf, buf + consumed, rem);
        *avail = rem;
        return (int)consumed;
    }

    size_t need = (size_t)content_len - body_have;
    *avail = 0;
    while (need > 0) {
        int want = (int)(need < cap ? need : cap);
        int n = SSL_read(ssl, buf, want);
        if (n <= 0) return -1;
        if ((size_t)n > need) {
            size_t rem = (size_t)n - need;
            memmove(buf, buf + need, rem);
            *avail = rem;
            need = 0;
        } else {
            need -= (size_t)n;
        }
    }
    return (int)(hdr_end + (size_t)content_len);
}

struct sess_box {
    SSL_SESSION *sess;
};

static int new_sess_cb(SSL *ssl, SSL_SESSION *sess) {
    struct sess_box *box = (struct sess_box *)SSL_get_ex_data(ssl, 0);
    if (box && box->sess == NULL) {
        box->sess = sess;
        return 1; /* retain ownership */
    }
    return 0;
}

static void record_ssl_meta(SSL *ssl, struct thread_result *res) {
    if (res->negotiated_cipher[0] == '\0') {
        const char *c = SSL_get_cipher_name(ssl);
        if (c) snprintf(res->negotiated_cipher, sizeof(res->negotiated_cipher), "%s", c);
        const char *g = SSL_get0_group_name(ssl);
        if (g) snprintf(res->negotiated_group, sizeof(res->negotiated_group), "%s", g);
    }
}

static void *worker_fn(void *arg) {
    struct thread_result *res = (struct thread_result *)arg;
    char *buf = malloc(65536);
    if (!buf) {
        atomic_store(&g_setup_failed, 1);
        pthread_barrier_wait(&g_ready_barrier);
        return NULL;
    }

    if (g_cfg.mode == MODE_KEEPALIVE) {
        int fd = -1;
        SSL *ssl = NULL;
        int ok = 0;
        for (int attempt = 0; attempt < 4 && !ok; attempt++) {
            sem_wait(&g_hs_sem);
            fd = tcp_connect(g_cfg.host, g_cfg.port);
            if (fd >= 0) {
                ssl = SSL_new(g_ctx);
                SSL_set_tlsext_host_name(ssl, g_cfg.sni);
                SSL_set_fd(ssl, fd);
                if (SSL_connect(ssl) == 1) {
                    ok = 1;
                    record_ssl_meta(ssl, res);
                } else {
                    SSL_free(ssl);
                    ssl = NULL;
                    close(fd);
                    fd = -1;
                }
            }
            sem_post(&g_hs_sem);
            if (!ok) usleep(100000);
        }
        if (!ok) {
            atomic_store(&g_setup_failed, 1);
            pthread_barrier_wait(&g_ready_barrier);
            free(buf);
            return NULL;
        }

        pthread_barrier_wait(&g_ready_barrier);
        size_t avail = 0;
        while (atomic_load_explicit(&g_phase, memory_order_relaxed) < 2) {
            int ph = atomic_load_explicit(&g_phase, memory_order_relaxed);
            uint64_t t0 = now_ns();
            int body = 0;
            int n = (ssl_write_all(ssl, g_req_buf, g_req_len) == 0)
                ? read_http_response(ssl, buf, 65536, &avail, &body)
                : -1;
            uint64_t dt_us = (now_ns() - t0) / 1000;
            if (n < 0) {
                if (ph == 1) res->err++;
                SSL_free(ssl);
                close(fd);
                avail = 0;
                sem_wait(&g_hs_sem);
                fd = tcp_connect(g_cfg.host, g_cfg.port);
                ssl = (fd >= 0) ? SSL_new(g_ctx) : NULL;
                int reok = 0;
                if (ssl) {
                    SSL_set_tlsext_host_name(ssl, g_cfg.sni);
                    SSL_set_fd(ssl, fd);
                    if (SSL_connect(ssl) == 1) reok = 1;
                }
                sem_post(&g_hs_sem);
                if (!reok) {
                    if (ssl) { SSL_free(ssl); ssl = NULL; }
                    if (fd >= 0) { close(fd); fd = -1; }
                    usleep(5000);
                    continue;
                }
                continue;
            }
            if (ph == 1) {
                res->ok++;
                res->bytes += (uint64_t)n;
                res->body_bytes = body;
                if (res->lat_count < MAX_SAMPLES_PER_THREAD) {
                    res->lat_us[res->lat_count++] = (uint32_t)(dt_us > UINT32_MAX ? UINT32_MAX : dt_us);
                }
            }
        }
        if (ssl) { SSL_shutdown(ssl); SSL_free(ssl); }
        if (fd >= 0) close(fd);
    } else {
        struct sess_box box = { .sess = NULL };
        if (g_cfg.mode == MODE_RESUME) {
            sem_wait(&g_hs_sem);
            int fd = tcp_connect(g_cfg.host, g_cfg.port);
            SSL *ssl = (fd >= 0) ? SSL_new(g_ctx) : NULL;
            int got = 0;
            if (ssl) {
                SSL_set_ex_data(ssl, 0, &box);
                SSL_set_tlsext_host_name(ssl, g_cfg.sni);
                SSL_set_fd(ssl, fd);
                size_t avail = 0;
                if (SSL_connect(ssl) == 1 &&
                    ssl_write_all(ssl, g_req_buf, g_req_len) == 0 &&
                    read_http_response(ssl, buf, 65536, &avail, NULL) > 0) {
                    record_ssl_meta(ssl, res);
                    if (!box.sess) {
                        char tmp[16];
                        SSL_read(ssl, tmp, sizeof(tmp));
                    }
                    got = (box.sess != NULL);
                }
                SSL_shutdown(ssl);
                SSL_free(ssl);
            }
            if (fd >= 0) close(fd);
            sem_post(&g_hs_sem);
            if (!got) {
                atomic_store(&g_setup_failed, 1);
                pthread_barrier_wait(&g_ready_barrier);
                free(buf);
                return NULL;
            }
        }

        pthread_barrier_wait(&g_ready_barrier);
        while (atomic_load_explicit(&g_phase, memory_order_relaxed) < 2) {
            int ph = atomic_load_explicit(&g_phase, memory_order_relaxed);
            uint64_t t0 = now_ns();
            int fd = tcp_connect(g_cfg.host, g_cfg.port);
            if (fd < 0) {
                if (ph == 1) res->err++;
                usleep(1000);
                continue;
            }
            SSL *ssl = SSL_new(g_ctx);
            SSL_set_tlsext_host_name(ssl, g_cfg.sni);
            SSL_SESSION *dup_sess = NULL;
            if (g_cfg.mode == MODE_RESUME && box.sess) {
                dup_sess = SSL_SESSION_dup(box.sess);
                if (dup_sess) {
                    SSL_set_session(ssl, dup_sess);
                }
            }
            SSL_set_fd(ssl, fd);
            size_t avail = 0;
            int body = 0;
            int n = -1;
            int reused = 0;
            if (SSL_connect(ssl) == 1) {
                record_ssl_meta(ssl, res);
                reused = SSL_session_reused(ssl);
                if (ssl_write_all(ssl, g_req_buf, g_req_len) == 0) {
                    n = read_http_response(ssl, buf, 65536, &avail, &body);
                }
            }
            uint64_t dt_us = (now_ns() - t0) / 1000;
            SSL_shutdown(ssl);
            SSL_free(ssl);
            if (dup_sess) SSL_SESSION_free(dup_sess);
            close(fd);
            if (n < 0) {
                if (ph == 1) res->err++;
            } else if (ph == 1) {
                res->ok++;
                if (reused) res->reused++;
                res->bytes += (uint64_t)n;
                res->body_bytes = body;
                if (res->lat_count < MAX_SAMPLES_PER_THREAD) {
                    res->lat_us[res->lat_count++] = (uint32_t)(dt_us > UINT32_MAX ? UINT32_MAX : dt_us);
                }
            }
        }
        if (box.sess) SSL_SESSION_free(box.sess);
    }

    free(buf);
    return NULL;
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a;
    uint32_t y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static double pct_ms(const uint32_t *sorted, size_t n, double p) {
    if (n == 0) return 0.0;
    size_t idx = (size_t)((p / 100.0) * (double)n);
    if (idx >= n) idx = n - 1;
    return (double)sorted[idx] / 1000.0;
}

int main(int argc, char **argv) {
    signal(SIGPIPE, SIG_IGN);
    g_cfg.host = "127.0.0.1";
    g_cfg.port = 443;
    g_cfg.sni = "bench.uws.internal";
    g_cfg.path = "/index.html";
    g_cfg.accept_enc = "";
    g_cfg.group = "X25519MLKEM768";
    g_cfg.cipher = "TLS_CHACHA20_POLY1305_SHA256";
    g_cfg.mode = MODE_KEEPALIVE;
    g_cfg.conns = 16;
    g_cfg.warmup_sec = 2;
    g_cfg.duration_sec = 8;

    for (int i = 1; i + 1 < argc; i += 2) {
        if (strcmp(argv[i], "--host") == 0) g_cfg.host = argv[i+1];
        else if (strcmp(argv[i], "--port") == 0) g_cfg.port = atoi(argv[i+1]);
        else if (strcmp(argv[i], "--sni") == 0) g_cfg.sni = argv[i+1];
        else if (strcmp(argv[i], "--path") == 0) g_cfg.path = argv[i+1];
        else if (strcmp(argv[i], "--accept-encoding") == 0) g_cfg.accept_enc = argv[i+1];
        else if (strcmp(argv[i], "--group") == 0) g_cfg.group = argv[i+1];
        else if (strcmp(argv[i], "--cipher") == 0) g_cfg.cipher = argv[i+1];
        else if (strcmp(argv[i], "--conns") == 0) g_cfg.conns = atoi(argv[i+1]);
        else if (strcmp(argv[i], "--warmup") == 0) g_cfg.warmup_sec = atoi(argv[i+1]);
        else if (strcmp(argv[i], "--duration") == 0) g_cfg.duration_sec = atoi(argv[i+1]);
        else if (strcmp(argv[i], "--mode") == 0) {
            if (strcmp(argv[i+1], "keepalive") == 0) g_cfg.mode = MODE_KEEPALIVE;
            else if (strcmp(argv[i+1], "cold") == 0) g_cfg.mode = MODE_COLD;
            else if (strcmp(argv[i+1], "resume") == 0) g_cfg.mode = MODE_RESUME;
            else { fprintf(stderr, "bad --mode %s\n", argv[i+1]); return 2; }
        }
    }

    const char *conn_hdr = (g_cfg.mode == MODE_KEEPALIVE) ? "keep-alive" : "close";
    if (g_cfg.accept_enc[0] != '\0') {
        g_req_len = snprintf(
            g_req_buf, sizeof(g_req_buf),
            "GET %s HTTP/1.1\r\nHost: %s\r\nAccept-Encoding: %s\r\nConnection: %s\r\n\r\n",
            g_cfg.path, g_cfg.sni, g_cfg.accept_enc, conn_hdr
        );
    } else {
        g_req_len = snprintf(
            g_req_buf, sizeof(g_req_buf),
            "GET %s HTTP/1.1\r\nHost: %s\r\nConnection: %s\r\n\r\n",
            g_cfg.path, g_cfg.sni, conn_hdr
        );
    }

    g_ctx = SSL_CTX_new(TLS_client_method());
    SSL_CTX_set_min_proto_version(g_ctx, TLS1_3_VERSION);
    SSL_CTX_set_max_proto_version(g_ctx, TLS1_3_VERSION);
    SSL_CTX_set_verify(g_ctx, SSL_VERIFY_NONE, NULL);
    if (SSL_CTX_set1_groups_list(g_ctx, g_cfg.group) != 1) {
        fprintf(stderr, "SSL_CTX_set1_groups_list(%s) failed\n", g_cfg.group);
        ERR_print_errors_fp(stderr);
        return 1;
    }
    if (SSL_CTX_set_ciphersuites(g_ctx, g_cfg.cipher) != 1) {
        fprintf(stderr, "SSL_CTX_set_ciphersuites(%s) failed\n", g_cfg.cipher);
        ERR_print_errors_fp(stderr);
        return 1;
    }
    if (g_cfg.mode == MODE_RESUME) {
        SSL_CTX_set_session_cache_mode(g_ctx, SSL_SESS_CACHE_CLIENT | SSL_SESS_CACHE_NO_INTERNAL_STORE);
        SSL_CTX_sess_set_new_cb(g_ctx, new_sess_cb);
    } else {
        SSL_CTX_set_session_cache_mode(g_ctx, SSL_SESS_CACHE_OFF);
    }

    sem_init(&g_hs_sem, 0, 8);
    pthread_barrier_init(&g_ready_barrier, NULL, (unsigned)(g_cfg.conns + 1));

    pthread_t *tids = calloc((size_t)g_cfg.conns, sizeof(pthread_t));
    struct thread_result *results = calloc((size_t)g_cfg.conns, sizeof(struct thread_result));
    for (int i = 0; i < g_cfg.conns; i++) {
        results[i].lat_us = malloc(MAX_SAMPLES_PER_THREAD * sizeof(uint32_t));
        pthread_create(&tids[i], NULL, worker_fn, &results[i]);
    }

    pthread_barrier_wait(&g_ready_barrier);
    if (atomic_load(&g_setup_failed)) {
        atomic_store(&g_phase, 2);
        for (int i = 0; i < g_cfg.conns; i++) pthread_join(tids[i], NULL);
        fprintf(stderr, "setup failed (check target connectivity / TLS params)\n");
        return 1;
    }

    if (g_cfg.warmup_sec > 0) sleep((unsigned)g_cfg.warmup_sec);
    uint64_t t_start = now_ns();
    atomic_store(&g_phase, 1);
    sleep((unsigned)g_cfg.duration_sec);
    atomic_store(&g_phase, 2);
    uint64_t t_end = now_ns();

    for (int i = 0; i < g_cfg.conns; i++) pthread_join(tids[i], NULL);

    double elapsed = (double)(t_end - t_start) / 1e9;
    uint64_t total_ok = 0, total_err = 0, total_reused = 0, total_bytes = 0;
    size_t total_samples = 0;
    int body_bytes = 0;
    const char *cipher_name = "", *group_name = "";
    for (int i = 0; i < g_cfg.conns; i++) {
        total_ok += results[i].ok;
        total_err += results[i].err;
        total_reused += results[i].reused;
        total_bytes += results[i].bytes;
        total_samples += results[i].lat_count;
        if (results[i].body_bytes > 0) body_bytes = results[i].body_bytes;
        if (results[i].negotiated_cipher[0]) cipher_name = results[i].negotiated_cipher;
        if (results[i].negotiated_group[0]) group_name = results[i].negotiated_group;
    }

    uint32_t *all = malloc((total_samples ? total_samples : 1) * sizeof(uint32_t));
    size_t pos = 0;
    for (int i = 0; i < g_cfg.conns; i++) {
        memcpy(all + pos, results[i].lat_us, results[i].lat_count * sizeof(uint32_t));
        pos += results[i].lat_count;
        free(results[i].lat_us);
    }
    qsort(all, total_samples, sizeof(uint32_t), cmp_u32);

    printf(
        "{\"mode\":\"%s\",\"conns\":%d,\"path\":\"%s\",\"enc\":\"%s\","
        "\"group\":\"%s\",\"cipher\":\"%s\",\"body_bytes\":%d,"
        "\"elapsed_s\":%.3f,\"ok\":%llu,\"err\":%llu,\"reused\":%llu,"
        "\"rps\":%.2f,\"mbps\":%.2f,"
        "\"p50_ms\":%.3f,\"p95_ms\":%.3f,\"p99_ms\":%.3f,\"p999_ms\":%.3f,\"max_ms\":%.3f}\n",
        g_cfg.mode == MODE_KEEPALIVE ? "keepalive" : (g_cfg.mode == MODE_COLD ? "cold" : "resume"),
        g_cfg.conns, g_cfg.path, g_cfg.accept_enc,
        group_name, cipher_name, body_bytes,
        elapsed, (unsigned long long)total_ok, (unsigned long long)total_err, (unsigned long long)total_reused,
        (double)total_ok / elapsed,
        ((double)total_bytes / (1024.0 * 1024.0)) / elapsed,
        pct_ms(all, total_samples, 50.0),
        pct_ms(all, total_samples, 95.0),
        pct_ms(all, total_samples, 99.0),
        pct_ms(all, total_samples, 99.9),
        pct_ms(all, total_samples, 100.0)
    );

    free(all);
    free(results);
    free(tids);
    SSL_CTX_free(g_ctx);
    return 0;
}
