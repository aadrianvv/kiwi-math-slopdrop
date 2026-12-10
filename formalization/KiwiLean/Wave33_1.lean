import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sublists
import Mathlib.Logic.Function.Iterate

/-! Archer–Laudone, Conjecture 32. Permutations are words on 0,...,n−1.
This is the printed pointwise conjecture; the sequence-level version with a
universal quantifier over n inside each side has different quantifiers. -/

namespace KiwiLean.Wave33_1

/-- Follow the cycle from its proposed maximum. Drop the cycle if a larger
label is seen. On a permutation, at most n steps return to the start. -/
private def cycleFrom (p : List ℕ) (start : ℕ) : ℕ → ℕ → Option (List ℕ)
  | 0, _ => none
  | fuel+1, x =>
    let y := p[x]?.getD start
    if y = start then some [x]
    else if start < y then none
    else (cycleFrom p start fuel y).map (x :: ·)

/-- Write cycles with maxima first and in increasing order of maxima, then
erase their parentheses. -/
def theta (p : List ℕ) : List ℕ :=
  (List.range p.length).flatMap fun i => (cycleFrom p i p.length i).getD []

def avoids123 (p : List ℕ) : Bool :=
  (p.sublistsLen 3).all fun
    | [a,b,c] => !(a < b && b < c)
    | _ => true

private def onList (k : ℕ) (ps : List (List ℕ)) : ℕ :=
  ((ps.filter avoids123).filter fun p => theta^[k] p == p).length

def count (n k : ℕ) := onList k (List.range n).permutations'

theorem enumeration (n : ℕ) : (List.range n).permutations'.Nodup ∧
    ∀ p, p ∈ (List.range n).permutations' ↔ p.Perm (List.range n) :=
  ⟨(List.nodup_permutations_iff.mpr List.nodup_range).perm (List.permutations_perm_permutations' _), fun _ => List.mem_permutations'⟩

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem three_counts : count 3 1 = 2 ∧ count 3 3 = 5 ∧ count 3 9 = 5 := by
  decide +kernel

-- Splitting the exhaustive enumeration bounds the memory of kernel reduction.
private abbrev words7 := (List.range 7).permutations'
private def block (k j : ℕ) := onList k ((words7.drop (j*252)).take 252)
private def remainder (k j : ℕ) := onList k (words7.drop (j*252))

private theorem split (k j : ℕ) : remainder k j = block k j + remainder k (j+1) := by
  have e := List.take_append_drop 252 (words7.drop (j*252))
  have e' := congrArg (onList k) e
  simpa [onList,block,remainder,List.drop_drop,Nat.add_mul] using e'.symm

private theorem lastBlock (k : ℕ) : remainder k 20 = 0 := by
  have e : words7.drop (20*252) = [] := by
    apply List.drop_eq_nil_iff.mpr
    decide +kernel
  simp [remainder,e,onList]

private def exponent (i : Fin 4) : ℕ := [1,7,3,21][i.val]!

private theorem block0 : ∀ i : Fin 4, block (exponent i) 0 = 0 := by decide +kernel
private theorem block1 : ∀ i : Fin 4, block (exponent i) 1 = 0 := by decide +kernel
private theorem block2 : ∀ i : Fin 4, block (exponent i) 2 = 0 := by decide +kernel
private theorem block3 : ∀ i : Fin 4, block (exponent i) 3 = 0 := by decide +kernel
private theorem block4 : ∀ i : Fin 4, block (exponent i) 4 = 0 := by decide +kernel
private theorem block5 : ∀ i : Fin 4, block (exponent i) 5 = 0 := by decide +kernel
private theorem block6 : ∀ i : Fin 4, block (exponent i) 6 = 0 := by decide +kernel
private theorem block7 : ∀ i : Fin 4, block (exponent i) 7 = 0 := by decide +kernel
private theorem block8 : ∀ i : Fin 4, block (exponent i) 8 = 0 := by decide +kernel
private theorem block9 : ∀ i : Fin 4, block (exponent i) 9 = 0 := by decide +kernel
private theorem block10 : ∀ i : Fin 4, block (exponent i) 10 = 0 := by decide +kernel
private theorem block11 : ∀ i : Fin 4, block (exponent i) 11 = 0 := by decide +kernel
private theorem block12 : ∀ i : Fin 4, block (exponent i) 12 = 0 := by decide +kernel
private theorem block13 : ∀ i : Fin 4, block (exponent i) 13 = 0 := by decide +kernel
private theorem block14 : ∀ i : Fin 4, block (exponent i) 14 = 0 := by decide +kernel
private theorem block15 : ∀ i : Fin 4, block (exponent i) 15 = 0 := by decide +kernel
private theorem block16 : ∀ i : Fin 4, block (exponent i) 16 = (if i = 3 then 1 else 0) := by decide +kernel
private theorem block17 : ∀ i : Fin 4, block (exponent i) 17 = 0 := by decide +kernel
private theorem block18 : ∀ i : Fin 4, block (exponent i) 18 = 0 := by decide +kernel
private theorem block19 : ∀ i : Fin 4, block (exponent i) 19 = (if i = 3 then 1 else 0) := by decide +kernel

private theorem total (i : Fin 4) : count 7 (exponent i) = if i = 3 then 2 else 0 := by
  change remainder (exponent i) 0 = _
  iterate 20 rw [split]
  rw [lastBlock]
  simp only [Nat.reduceAdd,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19]
  split <;> decide

theorem seven_counts : count 7 1 = 0 ∧ count 7 7 = 0 ∧ count 7 3 = 0 ∧ count 7 21 = 2 :=
  ⟨total 0,total 1,total 2,total 3⟩

theorem pointwise_equivalence_fails :
    ¬ (∀ n ≥ 1, ∀ i ≥ 1, (count n i = count n 1 ↔ count n (3*i) = count n 3)) := by
  intro h
  have eqn := h 3 (by decide) 3 (by decide)
  obtain ⟨h₁,h₃,h₉⟩ := three_counts
  change count 3 3 = count 3 1 ↔ count 3 9 = count 3 3 at eqn
  omega

theorem coprime_direction_fails :
    Nat.Coprime 7 6 ∧ count 7 7 = count 7 1 ∧ count 7 (3*7) ≠ count 7 3 := by
  obtain ⟨h₁,h₇,h₃,h₂₁⟩ := seven_counts
  exact ⟨by decide,h₇.trans h₁.symm,by change count 7 21 ≠ count 7 3; omega⟩

#print axioms pointwise_equivalence_fails
#print axioms coprime_direction_fails

end KiwiLean.Wave33_1
