#!/usr/bin/env python3
"""Check every relative link in the repository's Markdown files.
Prints each link whose target file or directory does not exist and exits 1 if any.
Usage (repository root):  python3 review/tools/check_links.py
"""
import os, re, subprocess, sys
from urllib.parse import unquote

ROOT = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True).stdout.strip()
LINK = re.compile(r'\]\(\s*<?([^)\s>]+)>?(?:\s+"[^"]*")?\s*\)|href="([^"]+)"')


def links(text):
    for m in LINK.finditer(text):
        t = m.group(1) or m.group(2)
        if re.match(r"[a-zA-Z][a-zA-Z0-9+.-]*:", t) or t.startswith("#") or t.startswith("//"):
            continue
        yield t


def main():
    files = subprocess.run(["git", "ls-files", "*.md"], capture_output=True, text=True, cwd=ROOT).stdout.split("\n")
    bad = 0
    for f in filter(None, files):
        p = os.path.join(ROOT, f)
        if not os.path.exists(p) or f.startswith("review/pruned/"):   # reports of removed entries
            continue
        text = open(p, encoding="utf8").read()
        text = re.sub(r"```.*?```", "", text, flags=re.S)
        text = re.sub(r"\$`[^`\n]*`\$", "", text)  # GitHub inline math
        for t in links(text):
            target = unquote(t.split("#")[0])
            if not target:
                continue
            q = os.path.normpath(os.path.join(ROOT, target.lstrip("/")) if target.startswith("/") else os.path.join(os.path.dirname(p), target))
            if not os.path.exists(q):
                bad += 1
                print(f"{f}: {t}")
    print(f"{bad} broken relative link(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
