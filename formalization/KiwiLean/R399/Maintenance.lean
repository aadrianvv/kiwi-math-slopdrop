import KiwiLean.R399.Rules

/-!
# R399 §5: propagating through all levels simultaneously

Use a finite potential maximum rather than a particular scheduling
algorithm. A certificate at each level witnesses the only local facts
needed for the budget. Any admissible improvement propagates to all
finer levels while preserving the other certificates. This rules out
an improvement anywhere at a maximum, even if a propagation would
create new witnesses at several levels.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

variable {V C : Type*} [Fintype V] [LinearOrder V]
  {row : V → V → Prop} {P : Finset V → V → C}
  {a b k H q w m i : ℕ} {B : ℕ → Finset V} {U : Finset V}

/-- Level i has finer set B i, own set B (i+1), and coarser set
B (i+2). The dummy level m+1 is always empty. -/
structure Maintained (row : V → V → Prop) (P : Finset V → V → C)
    (q k H w m : ℕ) (B : ℕ → Finset V) : Prop where
  start : B 0 = univ
  dummy : B (m+1) = ∅
  nested : ∀ i ≤ m, B (i+1) ⊆ B i
  cert : ∀ i < m, Certificate row P q k H w (B i) (B (i+1)) (B (i+2))

namespace Maintained

def initial (V : Type*) [Fintype V] (j : ℕ) : Finset V := if j = 0 then univ else ∅

theorem init [Nonempty V] : Maintained row P q k H w m (initial V) := by
  refine ⟨by simp [initial],by simp [initial],?_,?_⟩
  · intro j _
    simp [initial]
  · intro j _
    have he (j : ℕ) : initial V (j+1) = ∅ := by simp [initial]
    rw [he,he (j+1)]
    exact Certificate.empty

/-- Add U to the own level and every finer one, leaving the others alone. -/
def propagate (B : ℕ → Finset V) (i : ℕ) (U : Finset V) (j : ℕ) :=
  if j ≤ i+1 then B j ∪ U else B j

omit [Fintype V] in
theorem subset_propagate (B : ℕ → Finset V) (i : ℕ) (U : Finset V) (j : ℕ) :
    B j ⊆ propagate B i U j := by
  unfold propagate
  split
  · exact subset_union_left
  · exact Subset.rfl

theorem propagate_valid (h : Maintained row P q k H w m B)
    (hr : Refiner row P b) (hi : i < m)
    (hu : Certificate row P q k H w (B i ∪ U) (B (i+1) ∪ U) (B (i+2))) :
    Maintained row P q k H w m (propagate B i U) := by
  refine ⟨by simp [propagate,h.start],?_,?_,?_⟩
  · simp [propagate,show ¬m+1 ≤ i+1 by omega,h.dummy]
  · intro j hj
    by_cases hj' : j+1 ≤ i+1
    · simp only [propagate,ite_eq_left hj',ite_eq_left (show j ≤ i+1 by omega)]
      exact union_subset_union (h.nested j hj) Subset.rfl
    · rw [propagate,ite_eq_right hj']
      exact (h.nested j hj).trans (subset_propagate _ _ _ _)
  · intro j hj
    by_cases he : j = i
    · subst j
      simpa only [propagate,ite_eq_left (show i ≤ i+1 by omega),ite_eq_left le_rfl,
        ite_eq_right (show ¬i+2 ≤ i+1 by omega)] using hu
    apply (h.cert j hj).grow hr (subset_propagate _ _ _ _) (subset_propagate _ _ _ _)
    rcases lt_or_gt_of_ne he with hlt | hgt
    · simp only [propagate,ite_eq_left (show j+1 ≤ i+1 by omega),
        ite_eq_left (show j+2 ≤ i+1 by omega)]
      have hs : (B (j+2) ∩ U).card ≤ (B (j+1) ∩ U).card := card_le_card (inter_subset_inter_right (u := U) (h.nested (j+1) hj))
      have h₁ := card_union_add_card_inter (B (j+1)) U
      have h₂ := card_union_add_card_inter (B (j+2)) U
      omega
    · simp only [propagate,ite_eq_right (show ¬j+1 ≤ i+1 by omega),
        ite_eq_right (show ¬j+2 ≤ i+1 by omega),le_refl]

def potential (m : ℕ) (B : ℕ → Finset V) := ∑ j ∈ range (m+1), (B j).card

omit [LinearOrder V] in
theorem potential_le (m : ℕ) (B : ℕ → Finset V) :
    potential m B ≤ (m+1)*Fintype.card V := by
  have hh := sum_le_card_nsmul (range (m+1)) (fun j => (B j).card)
    (Fintype.card V) (fun _ _ => card_le_univ _)
  simpa only [potential,card_range,nsmul_eq_mul,Nat.cast_id] using hh

omit [Fintype V] in
theorem strict_gain (hi : i < m) (hu : ¬ U ⊆ B (i+1)) :
    potential m B < potential m (propagate B i U) := by
  refine sum_lt_sum (fun j _ => card_le_card (subset_propagate B i U j))
    ⟨i+1,mem_range.mpr (by omega),?_⟩
  rw [propagate,ite_eq_left le_rfl]
  exact card_lt_card ⟨subset_union_left,fun h => hu (subset_union_right.trans h)⟩

/-- A maximum of the finite potential is simultaneously stable under
all three rules, despite their possible interleavings. -/
theorem exists_stable [Nonempty V] (m q H : ℕ) (hsym : ∀ u v, row u v = row v u)
    (ht : TraceBound row a) (hr : Refiner row P b) (hk : 1 ≤ k)
    (hw : (a*(8*k^2))^2 < 2^w) :
    ∃ B, Maintained row P q k H w m B ∧
      ∀ i < m, 4*q ≤ (B i).card → Damped row (P (B i)) (B (i+1)) k H := by
  let realizable (n : ℕ) := ∃ B, Maintained row P q k H w m B ∧ potential m B = n
  let bound := (m+1)*Fintype.card V
  have h₀ : realizable (potential m (initial V)) := ⟨_,init,rfl⟩
  obtain ⟨B,hB,hmax⟩ := Nat.findGreatest_spec (P := realizable) (n := bound)
    (potential_le _ _) h₀
  refine ⟨B,hB,?_⟩
  intro i hi ha
  apply (hB.cert i hi).damped_of_maximal (hB.nested i hi.le) ha hsym ht hr hk hw
  intro U hu
  by_contra hn
  have h' : realizable (potential m (propagate B i U)) :=
    ⟨_,hB.propagate_valid hr hi hu,rfl⟩
  have hle := Nat.le_findGreatest (P := realizable) (n := bound) (potential_le _ _) h'
  exact (strict_gain hi hn).not_ge (hle.trans hmax.ge)

end Maintained

end KiwiLean.R399
