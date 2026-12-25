#!/usr/bin/env python3
from itertools import product
from pathlib import Path

root = Path(__file__).resolve().parents[1]
path = root / "KiwiLean/Wave41_4Certificate.lean"
text = path.read_text()
if "private def perms5List" in text:
    print("Split certificate is already generated; leaving it unchanged")
    raise SystemExit(0)
if "public import Mathlib.Data.Fin.VecNotation\n" not in text:
    text = text.replace(
        "public import Mathlib.Data.Fin.Tuple.Basic\n",
        "public import Mathlib.Data.Fin.Tuple.Basic\npublic import Mathlib.Data.Fin.VecNotation\n",
    )

n = 5
functions = list(product(range(n), repeat=n))
permutations = [f for f in functions if len(set(f)) == n]
monotone = [f for f in functions if all(f[i] <= f[i + 1] for i in range(n - 1))]
assert len(functions) == 3125
assert len(permutations) == 120
assert len(monotone) == 126


def vector(f):
    return "![" + ",".join(map(str, f)) + "]"


def list_def(name, values):
    return f"private def {name} : List (Fin {n} → Fin {n}) :=\n  [" + ", ".join(vector(f) for f in values) + "]\n"


old_board = '''def boardCheck (n : ℕ) : Bool :=
  let states := allFunctions (List.finRange n) n
  let perms := states.filter permutationCheck
  (states.filter monotoneCheck).all fun f =>
    (perms.filter (admissibleCheck f)).all fun p =>
      let moves := next f p
      moves.all fun q => moves.all (joins f q)
'''
new_board = '''def allPerms (n : ℕ) : List (Fin n → Fin n) :=
  (allFunctions (List.finRange n) n).filter permutationCheck

def monotoneStates (n : ℕ) : List (Fin n → Fin n) :=
  (allFunctions (List.finRange n) n).filter monotoneCheck

def rowCheckWith {n : ℕ} (perms : List (Fin n → Fin n)) (f : Fin n → Fin n) : Bool :=
  (perms.filter (admissibleCheck f)).all fun p =>
    let moves := next f p
    moves.all fun q => moves.all (joins f q)

def rowCheck (n : ℕ) (f : Fin n → Fin n) : Bool :=
  rowCheckWith (allPerms n) f

def boardCheck (n : ℕ) : Bool :=
  (monotoneStates n).all (rowCheck n)
'''
assert text.count(old_board) == 1
text = text.replace(old_board, new_board)
text = text.replace('''  let states := allFunctions (List.finRange n) n
  let perms := states.filter permutationCheck
''', '''  let perms := allPerms n
''')
text = text.replace('have hf\' : f ∈ states.filter monotoneCheck := by',
                    'have hf\' : f ∈ monotoneStates n := by')
assert 'states.filter monotoneCheck' not in text

old_check = '''set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem check5 : boardCheck 5 = true := by decide +kernel
'''
assert text.count(old_check) == 1
parts = [list_def("perms5List", permutations), list_def("monotone5List", monotone)]
for name, statement in [
    ("perms5_eq", "allPerms 5 = perms5List"),
    ("monotone5_eq", "monotoneStates 5 = monotone5List"),
]:
    parts.append(f'''set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem {name} : {statement} := by
  decide +kernel
''')
for i, f in enumerate(monotone):
    parts.append(f'''set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem row5_{i} : rowCheckWith perms5List {vector(f)} = true := by
  decide +kernel
''')
branches = " | ".join(["rfl"] * len(monotone))
proofs = "\n".join(f"  · exact row5_{i}" for i in range(len(monotone)))
parts.append(f'''private theorem check5 : boardCheck 5 = true := by
  unfold boardCheck
  rw [monotone5_eq]
  apply List.all_eq_true.mpr
  intro f hf
  unfold rowCheck
  rw [perms5_eq]
  simp only [monotone5List, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with {branches}
{proofs}
''')
text = text.replace(old_check, "\n".join(parts))
path.write_text(text)
print(f"Generated {len(permutations)} permutation entries and {len(monotone)} independent row proofs in {path}")
