import KiwiLean.P4b.LampertiBlock
import KiwiLean.P4b.BarrierPrice

/-! A decaying positive level on the infinite past, bounded using only
finite-dimensional laws and the stationary zero-level probability. -/
namespace KiwiLean.P4b.LampertiLaw
open Filter MeasureTheory ProbabilityTheory Set Real Gauss

variable {h c r : ℝ} (L : LampertiLaw h)

theorem tail_price (hh : 0 < h) (hh' : h < 1) (hc : 0 < c) (hr : 0 < r) :
    ∃ D : ℝ, 0 < D ∧ ∀ {T δ : ℝ}, 0 ≤ T → 0 < δ → δ < 1 →
      L.μ.real (below L.X (Iic T) (fun s ↦ c * exp (-r*s))) ≤
        exp (D/δ) * survival L.samples L.μ T ^ (1-δ) := by
  obtain ⟨D,hD,hp⟩ := barrier_price (show 0 < exp (-1) / 2 by positivity) hc hr
  refine ⟨D,hD,?_⟩
  intro T δ hT hd hd'
  let := (Set.nonempty_Icc.mpr hT).to_subtype
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (↥(Icc 0 T))
  have hl := grid_tendsto (X := L.samples) L.measurable L.paths hz
  refine ge_of_tendsto ((hl.rpow_const (p := 1-δ) (.inr (sub_nonneg.mpr hd'.le))).const_mul
      (exp (D/δ))) (Eventually.of_forall fun n ↦ ?_)
  let t : ↥(prefixes z n) → ℝ := fun i ↦ i
  have ht (i) : t i ∈ Icc 0 T := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp i.property
    change (i:ℝ) ∈ Icc 0 T
    rw [← hj]
    exact (z j).property
  have hlower (i j) (hij : |t i-t j| ≤ 1) : exp (-1) / 2 ≤ R h |t i-t j| := by
    refine le_trans ?_ (R_lower hh hh' (abs_nonneg _))
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (t i - t j)])
  have he := hp t (L.grid_law t) (fun i ↦ (ht i).1) (fun i ↦ by simp [R_zero hh])
    (fun i j ↦ (R_pos hh hh' (abs_nonneg _)).le) hlower hd
  rw [← orthant_law (gaussian_grid L.gaussian t).aemeasurable] at he
  refine le_trans (measureReal_mono ?_) he
  exact fun ω hw i ↦ hw (t i) (ht i).2

#print axioms tail_price
end KiwiLean.P4b.LampertiLaw
