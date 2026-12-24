module

public import KiwiLean.S0689.Lp
public import Mathlib.Analysis.Normed.Group.Quotient

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

open scoped ENNReal Topology

def relations (p : ℕ → ℤ) (A : PositiveWeights) : AddSubgroup (Seq A) where
  carrier := {x | ∃ c : ℕ →₀ ℤ, ofFinsupp A c = x ∧ General.weightedSum p c = 0}
  zero_mem' := ⟨0, by simp, by simp [General.weightedSum]⟩
  add_mem' := by
    rintro x y ⟨c, rfl, hc⟩ ⟨d, rfl, hd⟩
    exact ⟨c + d, by simp, by rw [General.weightedSum_add, hc, hd, add_zero]⟩
  neg_mem' := by
    rintro x ⟨c, rfl, hc⟩
    exact ⟨-c, by simp, by rw [General.weightedSum_neg, hc, neg_zero]⟩

theorem mem_relations_iff (p : ℕ → ℤ) (A : PositiveWeights) (x : Seq A) :
    x ∈ relations p A ↔ ∃ c : ℕ →₀ ℤ, ofFinsupp A c = x ∧ General.weightedSum p c = 0 :=
  Iff.rfl

theorem one_div_M_le_dist_of_mem_relations
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ} {x y : Seq A}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hx : x ∈ relations p A) (hy : y ∈ relations p A) (hxy : x ≠ y) :
    1 / M ≤ dist x y := by
  rcases hx with ⟨c, rfl, hc⟩
  rcases hy with ⟨d, rfl, hd⟩
  apply one_div_M_le_dist_ofFinsupp_of_relations hp0 hp hM hratio hc hd
  intro hcd
  apply hxy
  rw [hcd]

theorem isClosed_relations
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ)) :
    IsClosed (relations p A : Set (Seq A)) := by
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm _ subset_closure
  intro x hx
  by_contra hxL
  have hclose := Metric.mem_closure_iff.mp hx
  obtain ⟨y, hyL, hxy⟩ := hclose (1 / (3 * M)) (by positivity)
  have hyne : y ≠ x := by
    intro h
    subst y
    exact hxL hyL
  have hdistpos : 0 < dist x y := dist_pos.mpr (Ne.symm hyne)
  let η : ℝ := min (1 / (3 * M)) (dist x y / 2)
  have hη : 0 < η := lt_min (by positivity) (half_pos hdistpos)
  obtain ⟨z, hzL, hxz⟩ := hclose η hη
  have hzne : z ≠ y := by
    intro h
    subst z
    have hlt := hxz.trans_le (min_le_right (1 / (3 * M)) (dist x y / 2))
    linarith
  have hbound := one_div_M_le_dist_of_mem_relations hp0 hp hM hratio hyL hzL (Ne.symm hzne)
  have hlt : dist y z < 1 / M := by
    calc
      dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
      _ < 1 / (3 * M) + 1 / (3 * M) := by
        apply add_lt_add
        · rw [dist_comm y x]
          exact hxy
        · exact hxz.trans_le (min_le_left _ _)
      _ < 1 / M := by
        rw [show 1 / (3 * M) + 1 / (3 * M) = 2 / (3 * M) by ring]
        rw [div_lt_div_iff₀ (by positivity : 0 < 3 * M) hM]
        nlinarith
  exact (not_lt_of_ge hbound) hlt

theorem completeSpace_relations_quotient
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ)) :
    CompleteSpace (Seq A ⧸ relations p A) := by
  let _ : IsClosed (relations p A : Set (Seq A)) := isClosed_relations hp0 hp hM hratio
  infer_instance

end

end KiwiLean.S0689.Weighted
