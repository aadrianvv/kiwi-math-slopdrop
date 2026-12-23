from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / "KiwiLean" / "S0410"
OUT = BASE / "Census"
LIMIT = 2000


def partitions():
    result = []
    for a in range(52):
        lo = a + 1
        while lo <= 52:
            size = 0
            hi = lo
            while hi <= 52:
                count = (54 - hi) * (53 - hi) // 2
                if size + count > LIMIT:
                    break
                size += count
                hi += 1
            result.append((a, lo, hi, size))
            lo = hi
    return result


def module(imports, body):
    return "module\n\n" + "".join(f"public import {item}\n" for item in imports) + "\n@[expose] public section\n\nnamespace KiwiLean.S0410\n\n" + body + "\nend KiwiLean.S0410\n"


def main():
    chunks = partitions()
    assert sum(item[3] for item in chunks) == 341055
    assert max(item[3] for item in chunks) <= LIMIT
    OUT.mkdir(exist_ok=True)
    rows = ",\n  ".join(f"⟨{a}, {lo}, {hi}⟩" for a, lo, hi, _ in chunks)
    chunks_body = f"""structure CensusChunk where
  a : ℕ
  lo : ℕ
  hi : ℕ

def censusChunks : List CensusChunk := [
  {rows}]

def chunkCensus : Bool :=
  censusChunks.all (fun r => censusCRange r.a r.lo r.hi)

def chunkCoversPair (r : CensusChunk) (a b : ℕ) : Bool :=
  r.a == a && decide (r.lo ≤ b) && decide (b < r.hi)

def censusPairsCovered : Bool :=
  (List.range 52).all (fun a =>
    (List.range (52-a)).all (fun db =>
      censusChunks.any (fun r => chunkCoversPair r a (a+1+db))))

theorem censusPairsCovered_eq : censusPairsCovered = true := by
  decide +kernel
"""
    (BASE / "CensusChunks.lean").write_text(module(["KiwiLean.S0410.CensusDef"], chunks_body))
    imports = []
    for index, (a, lo, hi, _) in enumerate(chunks):
        name = f"Chunk{index:03d}"
        imports.append(f"KiwiLean.S0410.Census.{name}")
        body = f"""set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem census_chunk_{index:03d} : censusCRange {a} {lo} {hi} = true := by
  decide +kernel
"""
        (OUT / f"{name}.lean").write_text(module(["KiwiLean.S0410.CensusChunks"], body))
    (OUT / "All.lean").write_text(module(imports, ""))
    theorem_names = ", ".join(f"census_chunk_{index:03d}" for index in range(len(chunks)))
    certified_body = f"""set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem chunkCensus_certified : chunkCensus = true := by
  simp [chunkCensus, censusChunks, {theorem_names}]
"""
    (OUT / "Certified.lean").write_text(module(["KiwiLean.S0410.Census.All"], certified_body))
    print(f"generated {len(chunks)} chunks covering {sum(item[3] for item in chunks)} quartets")


if __name__ == "__main__":
    main()
