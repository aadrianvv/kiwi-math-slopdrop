import KiwiLean.P4e.DensityFlux
import KiwiLean.P4e.DensityInterpolation

/-! The two last-zero density transfers, and the unconditional endpoint
at one. The opposite endpoint uses one-sided persistence. -/
namespace KiwiLean.P4e
open Filter MeasureTheory ProbabilityTheory KiwiLean.P4b
open scoped Topology
noncomputable section

variable {H : ℝ} (F : FBM H)

theorem tail_approx (hH : 0 < H) (hH' : H < 1) :
    PowerApprox (lastZeroTail F) H (lastZeroConstant F) (min H (1-H)) := by
  refine ⟨errorConstant F,errorConstant_pos F,?_⟩
  have hr : 0 < min H (1-H) := lt_min hH (sub_pos.mpr hH')
  have hl : Tendsto (fun x : ℝ ↦ x ^ min H (1-H)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hr.ne'] using
      (Real.continuous_rpow_const hr.le).continuousWithinAt
        (x := (0:ℝ)) (s := Set.Ioi 0) |>.tendsto
  filter_upwards [hl.eventually_lt_const (by norm_num : (0:ℝ) < 1/8),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with x hρ hx hx'
  exact (Window.mk H x hH hH' hx hx' hρ.le).zero_error F

theorem last_zero_density_at_one (hH : 0 < H) (hH' : H < 1) :
    RelativePower (fun x ↦ zeroDensity F (1-x)) (H-1)
      (H*lastZeroConstant F) (min H (1-H)/2) := by
  apply (tail_approx F hH hH').density (lastZeroConstant_pos F hH) hH hH'.le
    (lt_min hH (sub_pos.mpr hH')) ((min_le_left _ _).trans hH'.le)
  intro x r hx hx' hr hr'
  have hu : 0 < x-x*r := by nlinarith
  have hv : x+x*r < 1 := by nlinarith
  have hp := mul_pos hx hr
  have h₁ := (tail_flux F hx hv (le_add_of_nonneg_right hp.le)).2
  have h₂ := (tail_flux F hu (show x < 1 by linarith) (sub_le_self _ hp.le)).1
  refine ⟨1-x,by linarith,Or.inl ⟨?_,?_⟩⟩
  · linarith only [h₁]
  · linarith only [h₂]

theorem last_zero_density_at_zero (hH : 0 < H) (hH' : H < 1) {D δ : ℝ}
    (hD : 0 < D) (hd : 0 < δ) (hd' : δ ≤ 1) (hq : PowerApprox (before F) (1-H) D δ) :
    RelativePower (zeroDensity F) (-H) ((1-H)*D) (δ/2) := by
  rw [show -H = (1-H)-1 by ring]
  apply hq.density hD (sub_pos.mpr hH') (sub_le_self _ hH.le) hd hd'
  intro x r hx hx' hr hr'
  have hu : 0 < x-x*r := by nlinarith
  have hv : x+x*r < 1 := by nlinarith
  have hp := mul_pos hx hr
  have h₁ := (density_flux F hx hv (le_add_of_nonneg_right hp.le)).1
  have h₂ := (density_flux F hu (show x < 1 by linarith) (sub_le_self _ hp.le)).2
  refine ⟨x,le_rfl,Or.inr ⟨?_,?_⟩⟩
  · linarith only [h₂]
  · linarith only [h₁]

/-- §4, including a version of the density defined at every interior point.
The interior law statement is for every half-open subinterval, not merely
a weak derivative or an almost-everywhere estimate. -/
theorem last_zero_upper_endpoint (hH : 0 < H) (hH' : H < 1) :
    0 < lastZeroConstant F ∧
    RelativePower (lastZeroTail F) H (lastZeroConstant F) (min H (1-H)) ∧
    (∀ a b : ℝ, 0 < a → b < 1 → a ≤ b →
       IntervalIntegrable (zeroDensity F) volume a b ∧
       (∫ z in a..b, zeroDensity F z) =
         F.μ.real {ω | lastZero (F.block 1 ω) ∈ Set.Ico a b}) ∧
    RelativePower (fun x ↦ zeroDensity F (1-x)) (H-1)
      (H*lastZeroConstant F) (min H (1-H)/2) :=
  ⟨(last_zero_at_one F hH hH').1,(last_zero_at_one F hH hH').2,
    fun _ _ ha hb hab ↦ ⟨density_integrable F ha hb hab,density_integral F ha hb hab⟩,
    last_zero_density_at_one F hH hH'⟩

#print axioms last_zero_density_at_zero
#print axioms last_zero_upper_endpoint
end
end KiwiLean.P4e
