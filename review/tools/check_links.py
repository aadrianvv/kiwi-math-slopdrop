#!/usr/bin/env python3
"""Check every relative link in the repository's Markdown files.
Check files and local Markdown fragments, including explicit named anchors.
Usage (repository root):  python3 review/tools/check_links.py
"""
import os, re, subprocess, sys
from functools import lru_cache
from urllib.parse import unquote

ROOT = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True).stdout.strip()
LINK = re.compile(r'\]\(\s*<?([^)\s>]+)>?(?:\s+"[^"]*")?\s*\)|href="([^"]+)"')


def links(text):
    for m in LINK.finditer(text):
        t = m.group(1) or m.group(2)
        if re.match(r"[a-zA-Z][a-zA-Z0-9+.-]*:", t) or t.startswith("//"):
            continue
        yield t


@lru_cache(maxsize=None)
def anchors(filename):
    with open(filename, encoding="utf8") as f:
        text = f.read()
    names = set(re.findall(r'<a\s+(?:name|id)="([^"]+)"', text))
    for heading in re.findall(r"^#{1,6}\s+(.+)$", text, re.M):
        heading = re.sub(r"\[([^]]+)\]\([^)]+\)", r"\1", heading)
        base = re.sub(r"[^\w -]", "", heading.strip().lower()).replace(" ", "-")
        slug, n = base, 0
        while slug in names:
            n += 1
            slug = f"{base}-{n}"
        names.add(slug)
    return names


def main():
    files = subprocess.run(["git", "ls-files", "*.md"], capture_output=True, text=True, cwd=ROOT).stdout.split("\n")
    bad = checked = 0
    for f in filter(None, files):
        p = os.path.join(ROOT, f)
        if not os.path.exists(p):
            print(f"Missing tracked file: {f}")
            bad += 1
            continue
        text = open(p, encoding="utf8").read()
        text = re.sub(r"```.*?```", "", text, flags=re.S)
        text = re.sub(r"\$`[^`\n]*`\$", "", text)  # GitHub inline math
        for t in links(text):
            checked += 1
            target = unquote(t.split("#")[0])
            fragment = unquote(t.partition("#")[2])
            q = os.path.normpath(os.path.join(ROOT, target.lstrip("/")) if target.startswith("/") else os.path.join(os.path.dirname(p), target))
            if not target:
                q = p
            if not os.path.exists(q) or (fragment and q.endswith(".md") and fragment not in anchors(q)):
                bad += 1
                print(f"{f}: {t}")
    print(f"{checked} local references checked, {bad} broken")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
