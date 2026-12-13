import KiwiLean.P4b.LevelOne
import KiwiLean.P4b.OrthantEnergy

/-! Compact zero-level survival is positive. We translate a bounded
positive-probability path event in one covariance-column direction. -/
namespace KiwiLean.P4b
open Filter MeasureTheory ProbabilityTheory Set Real Gauss

namespace Gauss

theorem lower_shift {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    {A : ι → ι → ℝ} (h : Centered μ A) (j : ι) (hd : A j j = 1) {a m : ℝ} (ha : 0 < a)
    (hm : 0 ≤ m) (hl : ∀ i, a ≤ A i j) :
    Orthant id μ (fun _ ↦ m) ^ 2 ≤ exp ((m/a)^2) * Orthant id μ 0 := by
  classical
  let := h.law.isProbabilityMeasure
  obtain ⟨M,hM,he⟩ := gaussian_factor h.law h.mean h.covar
  rw [Measure.map_id] at he
  let v : ι → ℝ := fun i ↦ if i = j then m/a else 0
  have hc (i : ι) : action A v i = m/a * A i j := by simp [v,action]
  have hv : energy A v = (m/a)^2 := by simp [energy,hc,v,hd,sq]
  have hm' : (fun _ ↦ m) - action A v ≤ 0 := by
    intro i
    change m - action A v i ≤ 0
    rw [hc,sub_nonpos]
    exact (div_mul_cancel₀ _ ha.ne').symm.trans_le (mul_le_mul_of_nonneg_left (hl i)
      (div_nonneg hm ha.le))
  have hg := gram_shift hM (fun _ ↦ m) v
  rw [hv,orthant_law (show AEMeasurable (applyRows M) (normal ι) by fun_prop),← he] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos _).le)
  exact fun _ hh ↦ le_trans hh hm'

end Gauss

namespace LampertiLaw
variable {h : ℝ} (L : LampertiLaw h)

lemma high_barrier_pos (T : ℝ) :
    ∃ n : ℕ, 0 < L.μ.real (below L.X (Icc 0 T) (fun _ ↦ (n:ℝ))) := by
  apply pos_of_cover
  filter_upwards [L.paths] with ω hω
  obtain ⟨z,hz⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (0:ℝ) T) hω.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt z
  exact ⟨n,fun t ht ↦ (hz (mem_image_of_mem _ ht)).trans hn.le⟩

theorem survival_pos (hh : 0 < h) (hh' : h < 1) {T : ℝ} (hT : 0 ≤ T) :
    0 < survival L.samples L.μ T := by
  obtain ⟨n,hn⟩ := L.high_barrier_pos T
  let := (Set.nonempty_Icc.mpr hT).to_subtype
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (↥(Icc 0 T))
  have ht := grid_tendsto (X := L.samples) L.measurable L.paths hz
  let a := exp (-h*T)/2
  have ha : 0 < a := by unfold a; positivity
  apply pos_of_mul_pos_right _ (exp_pos (((n:ℝ)/a)^2)).le
  refine lt_of_lt_of_le (pow_pos hn 2) (ge_of_tendsto (ht.const_mul (exp (((n:ℝ)/a)^2))) ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  let t : ↥(prefixes z m) → ℝ := fun i ↦ i
  have ht' (i) : t i ∈ Icc 0 T := by
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp i.property
    change (i:ℝ) ∈ Icc 0 T
    rw [← hk]
    exact (z k).property
  let j : ↥(prefixes z m) := ⟨z 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)⟩
  have hu (i) : a ≤ R h |t i-t j| := by
    have hu' : |t i - t j| ≤ T := abs_le.mpr ⟨by linarith [(ht' i).1,(ht' j).2],
      by linarith [(ht' i).2,(ht' j).1]⟩
    exact (div_le_div_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu' (neg_nonpos.mpr hh.le))) (by norm_num)).trans
        (R_lower hh hh' (abs_nonneg _))
  have he := lower_shift (L.grid_law t) j (by simp [R_zero hh]) ha (Nat.cast_nonneg n) hu
  rw [← orthant_law (gaussian_grid L.gaussian t).aemeasurable] at he
  refine le_trans (pow_le_pow_left₀ hn.le (measureReal_mono ?_) 2) he
  exact fun ω hw i ↦ hw (t i) (ht' i)

#print axioms survival_pos
end LampertiLaw
end KiwiLean.P4b
