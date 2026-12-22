#!/usr/bin/env python3
"""Build subject views from MSC metadata without changing manuscript paths or ranks."""
import csv
import re
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SUBJECTS = "integration/subjects.tsv"
LOOKUP = "integration/msc-fields.tsv"
CODES = "integration/msc2020-codes.txt"
DEST = "integration/subjects"
UNCLASSIFIED = "unclassified"
HEAD = ["| # | Result | ID | Status | Rev. | Primary MSC | Secondary MSC | Classification |",
        "|---:|:---|:---:|:---:|:---:|:---:|:---|:---:|"]


def read_tsv(root, name, columns):
    with (root / name).open(encoding="utf8", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)
        if reader.fieldnames != columns:
            raise ValueError(f"{name}: expected header {columns}")
        rows = list(reader)
        if any(set(row) != set(columns) or None in row.values() for row in rows):
            raise ValueError(f"{name}: malformed row")
        return rows


def load_taxonomy(root=ROOT):
    codes = {line.strip() for line in (root / CODES).read_text(encoding="utf8").splitlines()
             if line.strip() and not line.startswith("#")}
    if not codes or any(not re.fullmatch(r"[0-9]{2}(?:[A-Z]|[A-Z-][0-9]{2})?", c)
                        for c in codes):
        raise ValueError("Malformed MSC code register")
    top = {code for code in codes if len(code) == 2}
    if len(top) != 63:
        raise ValueError("MSC2020 must have exactly 63 root classes")
    mapping, fields = {}, {}
    for row in read_tsv(root, LOOKUP, ["prefix", "field", "title"]):
        code, field, title = row["prefix"], row["field"], row["title"]
        if code not in codes or code in mapping:
            raise ValueError(f"Invalid or duplicate MSC mapping prefix {code}")
        if (not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", field)
                or field == UNCLASSIFIED or not title or "|" in title):
            raise ValueError(f"Invalid field {field!r} for {code}")
        if field in fields and fields[field] != title:
            raise ValueError(f"Inconsistent presentation title for {field}")
        fields[field] = title
        mapping[code] = field
    if not top.issubset(mapping):
        raise ValueError(f"Missing MSC root mapping: {sorted(top - mapping.keys())}")
    fields[UNCLASSIFIED] = "Unclassified"
    return codes, mapping, fields


def field_for(code, codes, mapping):
    if code not in codes:
        raise ValueError(f"Unknown MSC2020 code {code!r}")
    for length in (5, 3, 2):
        prefix = code[:length]
        if prefix in mapping:
            return mapping[prefix]
    raise ValueError(f"No field mapping for {code}")


def load_subjects(rows, root=ROOT):
    codes, mapping, fields = load_taxonomy(root)
    ranked_ids = {row["id"] for row in rows}
    metadata = {}
    for row in read_tsv(root, SUBJECTS,
                        ["id", "primary_msc", "secondary_msc", "classification_status"]):
        key, primary = row["id"], row["primary_msc"]
        status = row["classification_status"]
        second = row["secondary_msc"].split()
        if key in metadata or key not in ranked_ids:
            raise ValueError(f"Duplicate or unknown subject ID {key}")
        if len(second) != len(set(second)) or primary in second:
            raise ValueError(f"Duplicate primary/secondary code for {key}")
        if status == UNCLASSIFIED:
            if primary or second:
                raise ValueError(f"Unclassified {key} cannot have assigned codes")
            field = UNCLASSIFIED
        elif status in {"assigned", "tentative"} and primary:
            field = field_for(primary, codes, mapping)
            for code in second:
                field_for(code, codes, mapping)
        else:
            raise ValueError(f"Invalid classification status or primary code for {key}")
        metadata[key] = (primary, second, status, field)
    if ranked_ids != metadata.keys():
        raise ValueError(f"Missing explicit subject rows for {sorted(ranked_ids - metadata.keys())[:30]}")
    return metadata, fields, codes, mapping


def render_subject_pages(rows, root=ROOT):
    """Return all rendered files and root README field block (without writing)."""
    # Delayed import avoids a cycle and reuses the established rank/review/status rendering.
    from build_readme import table_row
    metadata, fields, codes, mapping = load_subjects(rows, root)
    primary_rows = defaultdict(list)
    secondary_rows = defaultdict(list)
    for row in rows:
        primary, second, status, field = metadata[row["id"]]
        primary_rows[field].append(row)
        cross = {field_for(code, codes, mapping) for code in second} - {field}
        for other in cross:
            secondary_rows[other].append(row)

    index = ["# Browse by mathematical subject", "",
             "[Overview](../../README.md) | [Global ranking](../../RANKING.md) | "
             "[Subject metadata](../subjects.tsv) | [Classification rules](../SUBJECTS.md)", "",
             "Every contribution is counted once in its primary field; secondary classifications "
             "provide cross-listing but never increase the totals. A tentative tag is an "
             "editorial classification that still merits refinement, not a proof verdict.", "",
             "| Field | Primary entries | Tentative | Cross-listed |",
             "|---|---:|---:|---:|"]
    readme = ["Browse the [mathematical subject index](integration/subjects/README.md), "
              "derived from [MSC2020](https://msc2020.org/). Counts are by primary field; "
              "secondary tags provide cross-listing.", "",
              "| Field | Primary entries | Tentative | Cross-listed |",
              "|---|---:|---:|---:|"]
    generated = {}
    for field, title in fields.items():
        own, cross = primary_rows[field], secondary_rows[field]
        if not own and not cross:
            continue
        tentative = sum(metadata[row["id"]][2] == "tentative" for row in own)
        tail = f" | **{len(own)}** | {tentative} | {len(cross)} |"
        index.append(f"| [{title}]({field}.md)" + tail)
        readme.append(f"| [**{title}**]({DEST}/{field}.md)" + tail)
        page = [f"# {title}", "",
                "[All fields](README.md) | [Global ranking](../../RANKING.md) | "
                "[Overview](../../README.md)", "",
                f"**{len(own)} primary contributions** ({tentative} tentative); "
                f"**{len(cross)} cross-listed contributions**.", "",
                "## Primary entries", ""]
        for entries, label in ((own, ""), (cross, "Secondary classifications")):
            if label:
                page.extend(["", f"## {label}", "",
                             "The following entries have a different primary field.", ""])
            if not entries:
                page.append("None.")
                continue
            page.extend(HEAD)
            for row in entries:
                primary, second, status, _ = metadata[row["id"]]
                rendered = table_row(row, "../../")
                page.append(f"{rendered} {primary or '-'} | {' '.join(second) or '-'} | {status} |")
        generated[f"{DEST}/{field}.md"] = "\n".join(page).rstrip() + "\n"
    count = len(rows)
    tentative = sum(m[2] == "tentative" for m in metadata.values())
    cross_count = sum(map(len, secondary_rows.values()))
    total = f"| **Total** | **{count}** | {tentative} | {cross_count} |"
    index.append(total)
    readme.append(total)
    generated[f"{DEST}/README.md"] = "\n".join(index).rstrip() + "\n"
    if sum(map(len, primary_rows.values())) != count:
        raise ValueError("Inconsistent subject totals")
    return generated, readme


def build_subject_pages(rows, root=ROOT):
    generated, readme = render_subject_pages(rows, root)
    destination = root / DEST
    destination.mkdir(parents=True, exist_ok=True)
    for path in destination.glob("*.md"):
        if path.relative_to(root).as_posix() not in generated:
            path.unlink()  # only this explicitly generated directory belongs to this builder
    for name, text in generated.items():
        (root / name).write_text(text, encoding="utf8")
    print(f"Generated {len(generated)-1} subject pages for {len(rows)} entries")
    return readme


def verify_subject_pages(rows, root=ROOT):
    generated, readme = render_subject_pages(rows, root)
    actual = {f.relative_to(root).as_posix() for f in (root / DEST).glob("*.md")}
    if actual != generated.keys():
        raise ValueError("Unexpected/missing subject pages; rebuild with build_readme.py")
    for name, text in generated.items():
        if (root / name).read_text(encoding="utf8") != text:
            raise ValueError(f"Stale subject page: {name}")
    root_readme = (root / "README.md").read_text(encoding="utf8")
    marker = root_readme.split("<!-- generated:fields:begin -->", 1)[1]
    actual_block = marker.split("<!-- generated:fields:end -->", 1)[0].strip()
    if actual_block != "\n".join(readme).strip():
        raise ValueError("Stale subject table in the root README")


if __name__ == "__main__":
    from build_readme import ranking_with_novelty
    build_subject_pages(ranking_with_novelty())
