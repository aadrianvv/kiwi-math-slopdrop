import KiwiLean.Wave33_1

/-! The two new pairs of indecomposable atoms in Wave 12.2. As in Wave33_1
the permutation alphabet starts at zero. -/
namespace KiwiLean.Wave12_2
open KiwiLean.Wave33_1

def atom (p : List ℕ) : Prop :=
  p.Perm (List.range p.length) ∧
  ∀ i : Fin p.length, 0 < i.val → ¬ (p.take i.val).Perm (List.range i.val)

private def a := [2,5,10,8,6,9,3,11,7,4,1,0]
private def b := [11,0,2,10,1,5,9,4,6,3,8,7]
private def c := [8,2,9,11,6,12,5,3,10,4,7,1,0]
private def d := [12,0,8,10,7,3,11,1,2,9,4,6,5]

def pairedAtoms (n : ℕ) : Prop :=
  ∃ p q : List ℕ, p.length = n ∧ q.length = n ∧ p ≠ q ∧
    atom p ∧ atom q ∧ theta p = q ∧ theta q = p

theorem length_twelve : pairedAtoms 12 := by
  refine ⟨a,b,?_⟩
  unfold atom
  decide +kernel

theorem length_thirteen : pairedAtoms 13 := by
  refine ⟨c,d,?_⟩
  unfold atom
  decide +kernel

#print axioms length_twelve
#print axioms length_thirteen
end KiwiLean.Wave12_2
