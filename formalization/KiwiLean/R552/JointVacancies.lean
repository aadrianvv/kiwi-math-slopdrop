import KiwiLean.R552.MesoscopicVacancies

/-! # Joint vacancy bounds after bounded deletions

A simultaneous free event is factored one vertex at a time by actual
Gibbs conditioning. The factors need not be independent.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem jointVacancy_after_small_deletion {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    {x θ : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24)
    (hθ : 0 < θ) (hθU : θ ≤ 1/4) (hscale : x*d*θ^2 = 1)
    (A B : Finset V) (hAB : Disjoint A B) (hcard : A.card+B.card ≤ 6) :
    (θ/2)^B.card ≤ freeProbability (avoidVertices G A) x B ∧
      freeProbability (avoidVertices G A) x B ≤ (2*θ)^B.card := by
  induction B using Finset.induction_on with
  | empty => simp [freeProbability_empty _ hx.le]
  | insert b B hb ih =>
    have hcard' : A.card+B.card ≤ 5 := by rw [Finset.card_insert_of_notMem hb] at hcard; omega
    have hAB' := hAB.mono_right (Finset.subset_insert b B)
    have h₁ := ih hAB' (by omega)
    have hbb : b ∉ A∪B := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp hAB h (Finset.mem_insert_self _ _)
      · exact hb h
    have hA' : (A∪B).card ≤ 5 := (Finset.card_union_le A B).trans hcard'
    have h₂ := vacancy_after_small_deletion G hreg hd hx hxU hθ hθU hscale (A∪B) hA' hbb
    rw [Finset.card_insert_of_notMem hb,pow_succ,pow_succ,freeProbability_insert_exact _ hx.le,
      avoidVertices_union]
    exact ⟨mul_le_mul h₁.1 h₂.1 (by positivity) (freeProbability_nonneg _ hx.le _),
      mul_le_mul h₁.2 h₂.2 (freeProbability_nonneg _ hx.le _) (by positivity)⟩

#print axioms jointVacancy_after_small_deletion

end KiwiLean.R552
