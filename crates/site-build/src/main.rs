//! Minimal static site generator for the example lorem-ipsum blog.
//!
//! This is *not* part of the trusted/verified system: it only exists so uws
//! has realistic content to serve during development. The real blog brings
//! its own build and hands `uws-content-gen` a directory of files.
//!
//! Input layout:
//! ```text
//! site.txt            key: value lines (title, author, base_url, description)
//! posts/<slug>.md     front matter between `---` lines (title, date, summary)
//! static/**           copied verbatim
//! ```
//!
//! Usage: `uws-site-build <input dir> <output dir>`

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::{env, fs, process};

use pulldown_cmark::{Options, Parser, html};

struct Site {
    title: String,
    author: String,
    base_url: String,
    description: String,
}

struct Post {
    slug: String,
    title: String,
    date: String,
    summary: String,
    body_html: String,
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: {} <input dir> <output dir>", args[0]);
        process::exit(2);
    }
    if let Err(e) = run(Path::new(&args[1]), Path::new(&args[2])) {
        eprintln!("site-build: {e}");
        process::exit(1);
    }
}

fn run(input: &Path, output: &Path) -> Result<(), String> {
    let site = parse_site(&read(&input.join("site.txt"))?)?;
    let mut posts = Vec::new();
    for path in list_dir(&input.join("posts"))? {
        if path.extension().is_some_and(|e| e == "md") {
            posts.push(parse_post(&path)?);
        }
    }
    // Newest first; slug breaks ties so output is deterministic.
    posts.sort_by(|a, b| b.date.cmp(&a.date).then_with(|| a.slug.cmp(&b.slug)));

    if output.exists() {
        fs::remove_dir_all(output).map_err(|e| format!("clean {}: {e}", output.display()))?;
    }
    write(&output.join("index.html"), &render_index(&site, &posts))?;
    for p in &posts {
        write(
            &output.join("posts").join(&p.slug).join("index.html"),
            &render_post(&site, p),
        )?;
    }
    write(&output.join("404.html"), &render_404(&site))?;
    write(&output.join("feed.xml"), &render_feed(&site, &posts))?;
    copy_tree(&input.join("static"), output)?;
    eprintln!("site-build: {} posts -> {}", posts.len(), output.display());
    Ok(())
}

// --- parsing ---------------------------------------------------------------

fn parse_kv(text: &str) -> BTreeMap<String, String> {
    text.lines()
        .filter_map(|l| l.split_once(':'))
        .map(|(k, v)| (k.trim().to_string(), v.trim().to_string()))
        .collect()
}

fn parse_site(text: &str) -> Result<Site, String> {
    let mut kv = parse_kv(text);
    let mut take = |k: &str| {
        kv.remove(k)
            .ok_or_else(|| format!("site.txt: missing `{k}`"))
    };
    Ok(Site {
        title: take("title")?,
        author: take("author")?,
        base_url: take("base_url")?.trim_end_matches('/').to_string(),
        description: take("description")?,
    })
}

fn parse_post(path: &Path) -> Result<Post, String> {
    let text = read(path)?;
    let rest = text
        .strip_prefix("---\n")
        .ok_or_else(|| format!("{}: missing front matter", path.display()))?;
    let (front, body) = rest
        .split_once("\n---\n")
        .ok_or_else(|| format!("{}: unterminated front matter", path.display()))?;
    let mut kv = parse_kv(front);
    let mut take = |k: &str| {
        kv.remove(k)
            .ok_or_else(|| format!("{}: missing `{k}`", path.display()))
    };
    let slug = path.file_stem().unwrap().to_string_lossy().into_owned();
    if !slug
        .bytes()
        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
    {
        return Err(format!("{}: slug must be [a-z0-9-]", path.display()));
    }
    let date = take("date")?;
    if date.len() != 10 || date.as_bytes()[4] != b'-' || date.as_bytes()[7] != b'-' {
        return Err(format!("{}: date must be YYYY-MM-DD", path.display()));
    }
    let mut body_html = String::new();
    let opts = Options::ENABLE_TABLES | Options::ENABLE_STRIKETHROUGH | Options::ENABLE_FOOTNOTES;
    html::push_html(&mut body_html, Parser::new_ext(body, opts));
    Ok(Post {
        slug,
        title: take("title")?,
        date,
        summary: take("summary")?,
        body_html,
    })
}

// --- rendering -------------------------------------------------------------

fn esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            c => out.push(c),
        }
    }
    out
}

fn layout(site: &Site, title: &str, description: &str, main: &str) -> String {
    let page_title = if title == site.title {
        esc(title)
    } else {
        format!("{} · {}", esc(title), esc(&site.title))
    };
    format!(
        r#"<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{page_title}</title>
<meta name="description" content="{desc}">
<link rel="stylesheet" href="/style.css">
<link rel="icon" href="/favicon.svg" type="image/svg+xml">
<link rel="alternate" type="application/atom+xml" title="{site_title}" href="/feed.xml">
</head>
<body>
<header class="site"><a href="/">{site_title}</a><nav><a href="/feed.xml">Feed</a></nav></header>
<main>
{main}</main>
<footer>© {author}. Served by uws.</footer>
</body>
</html>
"#,
        desc = esc(description),
        site_title = esc(&site.title),
        author = esc(&site.author),
    )
}

fn render_index(site: &Site, posts: &[Post]) -> String {
    let mut main = String::from("<ul class=\"posts\">\n");
    for p in posts {
        let _ = writeln!(
            main,
            "<li><a href=\"/posts/{slug}/\">{title}</a><br><time datetime=\"{date}\">{date}</time> — {summary}</li>",
            slug = p.slug,
            title = esc(&p.title),
            date = p.date,
            summary = esc(&p.summary),
        );
    }
    main.push_str("</ul>\n");
    layout(site, &site.title, &site.description, &main)
}

fn render_post(site: &Site, p: &Post) -> String {
    let main = format!(
        "<article>\n<h1>{title}</h1>\n<p class=\"meta\"><time datetime=\"{date}\">{date}</time></p>\n{body}</article>\n",
        title = esc(&p.title),
        date = p.date,
        body = p.body_html,
    );
    layout(site, &p.title, &p.summary, &main)
}

fn render_404(site: &Site) -> String {
    layout(
        site,
        "Not found",
        "Page not found",
        "<h1>Not found</h1>\n<p>Nothing lives here. Try the <a href=\"/\">front page</a>.</p>\n",
    )
}

fn render_feed(site: &Site, posts: &[Post]) -> String {
    let updated = posts.first().map_or("1970-01-01", |p| p.date.as_str());
    let mut out = format!(
        r#"<?xml version="1.0" encoding="utf-8"?>
<feed xmlns="http://www.w3.org/2005/Atom">
<title>{title}</title>
<link href="{base}/"/>
<link rel="self" href="{base}/feed.xml"/>
<id>{base}/</id>
<updated>{updated}T00:00:00Z</updated>
<author><name>{author}</name></author>
"#,
        title = esc(&site.title),
        base = site.base_url,
        author = esc(&site.author),
    );
    for p in posts {
        let _ = write!(
            out,
            r#"<entry>
<title>{title}</title>
<link href="{base}/posts/{slug}/"/>
<id>{base}/posts/{slug}/</id>
<updated>{date}T00:00:00Z</updated>
<summary>{summary}</summary>
<content type="html">{content}</content>
</entry>
"#,
            title = esc(&p.title),
            base = site.base_url,
            slug = p.slug,
            date = p.date,
            summary = esc(&p.summary),
            content = esc(&p.body_html),
        );
    }
    out.push_str("</feed>\n");
    out
}

// --- fs helpers ------------------------------------------------------------

fn read(path: &Path) -> Result<String, String> {
    fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))
}

fn write(path: &Path, contents: &str) -> Result<(), String> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir).map_err(|e| format!("mkdir {}: {e}", dir.display()))?;
    }
    fs::write(path, contents).map_err(|e| format!("write {}: {e}", path.display()))
}

fn list_dir(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut out: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("read_dir {}: {e}", dir.display()))?
        .map(|e| e.map(|e| e.path()).map_err(|e| e.to_string()))
        .collect::<Result<_, _>>()?;
    out.sort();
    Ok(out)
}

fn copy_tree(from: &Path, to: &Path) -> Result<(), String> {
    if !from.exists() {
        return Ok(());
    }
    for path in list_dir(from)? {
        let dest = to.join(path.file_name().unwrap());
        if path.is_dir() {
            copy_tree(&path, &dest)?;
        } else {
            fs::create_dir_all(to).map_err(|e| e.to_string())?;
            fs::copy(&path, &dest).map_err(|e| format!("copy {}: {e}", path.display()))?;
        }
    }
    Ok(())
}
