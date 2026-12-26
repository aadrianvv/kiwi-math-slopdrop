import KiwiLean.S0003.GreenMixture

/-! Optimizing the distorted energy. No minimizing law is required
for the individual groups or for the combined target. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Green
namespace Comparison

variable {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : ι → Type*} {C : ι → ℝ}
    {G : (∀ i, Ω i) → ι → ι → ℝ} {η B : ℝ} (H : Comparison Ω C G η B)
include H

omit [Fintype ι] [Nonempty ι] in
lemma approximate {ε : ℝ} (p : 0 < ε) :
    ∃ w : ∀ i, Ω i, ∀ i, H.energy i (w i) ≤ 1/C i + ε := by
  apply Classical.axiomOfChoice (β := Ω) (r := fun i w => H.energy i w ≤ 1/C i + ε)
  intro i
  obtain ⟨_,⟨w,rfl⟩,_,h⟩ := (H.minimize i).exists_between
    (lt_add_of_pos_right (1/C i) p)
  exact ⟨w,h.le⟩

lemma lower (b : 0 ≤ B) (k : η ≤ 1) :
    (1-η)/(∑ i, C i) - B ∈ lowerBounds (costs G) := by
  rintro _ ⟨s,w,rfl⟩
  let e (i : ι) := H.energy i (w i)
  have D : 1/(∑ i, C i) ≤ selfCost s e := by
    refine (split_minimum C H.positive s).trans (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left ((H.minimize i).1 ⟨_,rfl⟩) (sq_nonneg _)
  have J := (abs_le.mp (mix_estimate s (e := e) b (H.local_error w) (H.cross w))).1
  have K := mul_le_mul_of_nonneg_left D (sub_nonneg.mpr k)
  rw [←mul_div_assoc,mul_one] at K
  linarith

lemma upper_trial (b : 0 ≤ B) (n : 0 ≤ η) {ε : ℝ} (p : 0 < ε) :
    ∃ y ∈ costs G, y ≤ (1+η)*(1/(∑ i, C i)+ε)+B := by
  obtain ⟨w,h⟩ := H.approximate p
  let s := optimum C H.positive
  let e (i : ι) := H.energy i (w i)
  have K : selfCost s e ≤ 1/(∑ i, C i)+ε := by
    have I := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (sq_nonneg (s.p i))
    simp_rw [mul_add] at I
    rw [Finset.sum_add_distrib,←Finset.sum_mul] at I
    have R : (∑ i, s.p i ^ 2 * (1/C i)) = 1/(∑ i, C i) := optimum_cost C H.positive
    rw [R] at I
    exact I.trans (add_le_add le_rfl (mul_le_of_le_one_left p.le s.squares))
  refine ⟨_,⟨s,w,rfl⟩,?_⟩
  have J := (abs_le.mp (mix_estimate s (e := e) b (H.local_error w) (H.cross w))).2
  linarith [mul_le_mul_of_nonneg_left K n]

theorem additive_error (b : 0 ≤ B) (n : 0 ≤ η) (k : η ≤ 1) :
    |(∑ i, C i) * minimumEnergy G - 1| ≤ η + B*(∑ i, C i) := by
  let T := ∑ i, C i
  have t : 0 < T := sum_pos C H.positive
  have L := H.lower b k
  have M : (costs G).Nonempty := by
    obtain ⟨y,hy,_⟩ := H.upper_trial b n one_pos
    exact ⟨y,hy⟩
  have Q : minimumEnergy G ≤ (1+η)*(1/T)+B := by
    by_contra! a
    let ε := (minimumEnergy G - ((1+η)*(1/T)+B))/(2*(1+η))
    have p : 0 < ε := div_pos (sub_pos.mpr a) (by positivity)
    obtain ⟨y,hy,j⟩ := H.upper_trial b n p
    have E : ε * (2*(1+η)) = minimumEnergy G - ((1+η)*(1/T)+B) :=
      div_mul_cancel₀ _ (by positivity)
    have V : minimumEnergy G ≤ y := csInf_le ⟨_,L⟩ hy
    change y ≤ (1+η)*(1/T+ε)+B at j
    linarith
  have D : (1-η)/T-B ≤ minimumEnergy G := le_csInf M L
  have U := mul_le_mul_of_nonneg_left Q t.le
  have W := mul_le_mul_of_nonneg_left D t.le
  rw [mul_add,mul_left_comm T (1+η),mul_div_cancel₀ _ t.ne',mul_one] at U
  rw [mul_sub,mul_div_cancel₀ _ t.ne'] at W
  change |T * minimumEnergy G - 1| ≤ η + B*T
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Comparison
end Green
end KiwiLean.S0003
