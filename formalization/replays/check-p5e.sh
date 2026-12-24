#!/usr/bin/env bash
# Replay the selected P5e endpoints and their full local import closure.
# --brownian: gamma(I₂) > 1/3.
# --direct: also gamma(I₂) < 1/2 and strict walk lower powers.
# --exact: adds exact isotropic walk laws and attained Brownian dimensions.
# --full (default): also the general cone cell interval, the classical first
# eigenvalue and the planar aperture formula. No general-cone walk transfer.
# P5E_FINGERPRINT_ONLY=1 checks source fingerprints and skips Lean.
# Optionally pin the aggregate source digest with P5E_SOURCE_SHA.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
mode="${1:---full}"
if (( $# > 1 )); then echo 'Usage: check-p5e.sh [--brownian|--direct|--exact|--full]' >&2; exit 2; fi
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

cat > "$work/closure.py" <<'PY'
import hashlib, os, re, sys
from pathlib import Path

mode = sys.argv[1]
work = Path(__file__).parent
options = {
    "--full": (["FullPlanarRestrictions", "WedgeRanked"], "e60fd853fcb100ba5528bf808d52fc3666b6941869a70a0171a95f01955e4c1f"),
    "--brownian": (["PlanarLower"], "f94ddfbb6207e98faba907abf838f6bede00bd633eaa0f7d4921e4d63ed00c80"),
    "--exact": (["PlanarBounds", "PlanarWalkExponent", "PlanarDimensionMaxima"], "63bce7d8d5611a9f1577882160545fa8272354a63bf91944e9c6444e40d97473"),
    "--direct": (["PlanarBounds"], "9727f8ea8e23e578672177053bbc5c11b610cd55ec269f64fb89d9d92330fbb8"),
}
if mode not in options:
    raise SystemExit("Expected --brownian, --direct, --exact or --full")
targets, expected_names = options[mode]
roots = ["KiwiLean.P5e." + x for x in targets]
def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()
for file, expected in {
    "lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lakefile.toml": "043dc29a5862f6c5d778a3743f84431ae8cd8fb1e8292be2a2ae7e9814e72a3e",
    "lake-manifest.json": "8e0e4c85b473e1bcd0e78102c1163ca3abb4c42c0467308fc53d943c4fdc869d",
}.items():
    actual = digest(Path(file).read_text(encoding="utf-8"))
    print(f"{file} SHA256={actual}")
    if actual != expected:
        raise SystemExit(f"Unreviewed toolchain or dependency change: {file}")
def scope_signature(module, theorem):
    f = Path("KiwiLean/P5e") / (module + ".lean")
    text = f.read_text(encoding="utf-8")
    # Include the ambient variables and imports that can affect elaboration.
    ambient = re.split(r"^theorem\s+", text, maxsplit=1, flags=re.M)[0]
    m = re.search(r"^theorem\s+" + re.escape(theorem) + r"(?=\s)(.*?)\s*:=\s*by\b", text, re.M | re.S)
    if not m or re.search(r"^(?:theorem|lemma|def)\s+", m[1], re.M):
        raise SystemExit(f"Cannot identify the public statement of {module}.{theorem}")
    return digest(" ".join((ambient + "\n" + m[0]).split()))

if mode == "--full":
    # Pin the five reviewed statements independently of changes to their proofs.
    checked_scopes = {
        ("FullPlanarRestrictions", "full_planar_restrictions"): "6be4be3892404b774ac7fdd860e6cc895e3124575d4d9e1ff0a89761f7b56b6f",
        ("FullPlanarRestrictions", "standard_planar_gaps"): "3e9f41b8d0486bd5a50fd56f9a8a09a549510aaa62df131f4c657dc378bbeeeb",
        ("ConeRanked", "ranked_interval"): "c2384250db0a123380cb024db35a0be3d382f64a8a09e2c273fd9c9b8b5ebe67",
        ("ConeRanked", "spectral_exit"): "c486b70a172b81958f9d416758e24c8c4854a1653623baa9330ffc6af0a31449",
        ("WedgeRanked", "wedge_interval"): "062ff2fdc566162fc9e3a1cf87608641fad2baade7c3cb5cb7d69fd04901147a",
    }
    for (module, theorem), expected in checked_scopes.items():
        if scope_signature(module, theorem) != expected:
            raise SystemExit(f"Review changed endpoint: {module}.{theorem}")
    print("Reviewed scopes: " + ", ".join(t for _, t in checked_scopes))

sources = {}
def visit(name):
    if name in sources:
        return
    path = Path(name.replace(".", "/") + ".lean")
    text = path.read_text(encoding="utf-8")
    sources[name] = digest(text)
    for line in text.splitlines():
        # The local proof files use one ordinary Lean import per line.
        if not re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s", line):
            continue
        if "KiwiLean" not in line:
            continue
        m = re.fullmatch(r"\s*(?:(?:public|private|meta)\s+)*import\s+(KiwiLean[\w.]+)\s*(?:--.*)?", line)
        if not m:
            raise SystemExit(f"Review local import syntax: {path}: {line}")
        visit(m.group(1))
for root in roots:
    visit(root)
names = sorted(sources)
name_hash = digest("\n".join(names))
source_hash = digest("".join(f"{n} {sources[n]}\n" for n in names))
print(f"{mode}: {len(names)} local modules; module-name SHA256={name_hash}")
print(f"P5E_SOURCE_SHA={source_hash}")
if name_hash != expected_names:
    raise SystemExit("Local module closure changed; review imports before updating its name digest")
pin = os.environ.get("P5E_SOURCE_SHA")
if pin and source_hash != pin:
    raise SystemExit("Source content does not match P5E_SOURCE_SHA")
if (work / "snapshot").exists() and (work / "snapshot").read_text().strip() != source_hash:
    raise SystemExit("Sources changed during replay")
(work / "snapshot").write_text(source_hash)
(work / "roots").write_text("\n".join(roots) + "\n")
files = [n.replace(".", "/") + ".lean" for n in names]
if len({Path(f).name for f in files} | {"Endpoints.lean"}) != len(files) + 1:
    raise SystemExit("Local basenames no longer unique; update replay log keys")
# The endpoint audit is additional: it cannot disappear if a source print is removed.
required = ["standard_planar_inputs", "standard_planar_gamma_gt_third"]
if mode != "--brownian":
    required += ["standard_planar_gamma_bounds", "standard_planar_walk_lower",
                 "standard_planar_simple_lower", "Bonus.stop_certificates",
                 "Bonus.stop_walk_powers", "Bonus.stop_simple_power"]
if mode in {"--exact", "--full"}:
    required += ["standard_planar_gap", "isotropic_limits", "isotropic_gamma",
                 "simple_limits", "standard_planar_dimension_maxima"]
if mode == "--full":
    required += [
        "standard_planar_gaps", "full_planar_restrictions",
        "Cone.Caps.ballMode", "Cone.Caps.BallMode.price", "Cone.Mesh.sphereMean_iff_harmonic",
        "Cone.Mesh.HarmonicPrice.range", "Cone.Mesh.HarmonicPrice.exit_power",
        "Cone.Mesh.HarmonicPrice.classical_first", "KBonus.strict_growth",
        "KOrder.growth", "KOrder.exponent_lt_half", "KOrder.interval_of_exit_power",
        "KOrder.whiteCone_image", "KOrder.exponent_whiten", "KOrder.covariant_interval",
        "KOrder.spectral_exit", "KOrder.ranked_interval",
        "Wedge.wedge_price", "Wedge.wedge_eigenvalue", "Wedge.wedge_interval",
    ]
audit = work / "Endpoints.lean"
audit.write_text("".join("import " + root + "\n" for root in roots) +
                 "".join("#print axioms KiwiLean.P5e." + n + "\n" for n in required))
(work / "files").write_bytes(b"".join(os.fsencode(f) + b"\0" for f in files + [audit]))
PY
python3 "$work/closure.py" "$mode"
if [[ "${P5E_FINGERPRINT_ONLY:-0}" == 1 ]]; then exit 0; fi
mapfile -t roots < "$work/roots"
lake build "${roots[@]}"
lake env lean --version | tee "$work/version"
grep -Eq 'version 4\.35\.0(,| |$)' "$work/version" || { echo "Unexpected Lean version" >&2; exit 1; }
lake env xargs -0 -P "${REPLAY_JOBS:-1}" -n 1 bash -euo pipefail -c '
    f="$1"
    printf "Checking %s\n" "$f"
    lean -j1 -DwarningAsError=true -Dpp.fullNames=true "$f" 2>&1 |
        tee "$0/${f##*/}.log"
' "$work" < "$work/files"

python3 "$work/closure.py" "$mode"
python3 - "$work" <<'PY'
import os, re, sys
from pathlib import Path

work = Path(sys.argv[1])
files = [Path(os.fsdecode(f)) for f in (work / "files").read_bytes().split(b"\0") if f]
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = 0
for f in files:
    requested = re.findall(r"^\s*#print\s+axioms\s+(\S+)", f.read_text(encoding="utf-8"), re.M)
    log = (work / (f.name + ".log")).read_text(encoding="utf-8")
    for name, deps in re.findall(
        r"^[ \t]*'([^\n]+?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])", log, re.M
    ):
        reports += 1
        extra = {x.strip() for x in deps.split(",") if x.strip()} - allowed
        if extra:
            raise SystemExit(f"{f}: {name} has unexpected axioms {sorted(extra)}")
        matched = [x for x in requested if name == x or name.endswith("." + x)]
        if matched:
            requested.remove(max(matched, key=len))
    if requested:
        raise SystemExit(f"{f}: missing reports for {requested}")
print(f"Checked {len(files)-1} modules plus the endpoint audit: {reports} standard-only axiom reports")
PY
