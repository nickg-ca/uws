# What this is

A unikernel demonstrating an extremely minimalistic web server that has no shell or tools or unused drivers. It has no syscalls or container runtime or even a filesystem and only exists to serve up web requests.

It's written in Rust, uses Verus to prove some of the security properties I want the system to have, and even has a completely custom post quantum TLS stack. (No cryptography expert has ever reviewed it)

# Provenance

As noted in [my blog post](https://nickg.ca/posts/uws/), it took billions of tokens from Gemini to produce this, along with many back and forth rounds of review for whether the proofs covered everything I wanted and to ensure the output was reasonably presentable and not just a result of an organically grown piece of code.

# Architecture

The code is the documentation. Good luck! AGENTS.md and docs/ exist as written by agents if you wish to read more.
