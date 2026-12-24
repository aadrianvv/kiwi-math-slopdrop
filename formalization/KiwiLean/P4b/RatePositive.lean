import KiwiLean.P4b.GaussianTransfer
import KiwiLean.P4b.IndependentGrid
import KiwiLean.P4b.SparseGrid
import KiwiLean.P4b.SpeedComparison

/-! Strict positivity of any limiting exponent. Thin out the observations
by a fixed factor and compare to an independent reference using the same
uniform perturbation as in the main argument. -/
namespace KiwiLean.P4b
open Real MeasureTheory ProbabilityTheory Filter Set Gauss
noncomputable section

universe u

variable {h a : ℝ} (L : LampertiLaw h)

theorem LampertiLaw.exponential_grid (hh : 0 < h) (hh' : h < 1) :
    ∃ b q : ℝ, 0 < b ∧ 0 < q ∧ ∀ n : ℕ,
      survival L.samples L.μ (b*n) ≤ (negMass ^ n)^q := by
  obtain ⟨C,hC,hE⟩ := sparse_cost hh hh'
  let ε := charge (4*C)*1
  obtain ⟨he,_,hq⟩ := charge_bounds (show 0 < 4*C by positivity) zero_lt_one le_rfl
  change ε ∈ Ioo (0:ℝ) (1/2) at he
  have hp : 0 < 1-4*C*ε := by
    change 1 + (1:ℝ)/2 ≤ (1-4*C*ε)*(1+1) at hq
    linarith
  obtain ⟨c,hc,hs⟩ := sparse_scale hh hh' he.1
  refine ⟨c*2,1-4*C*ε,by positivity,hp,?_⟩
  intro n
  let t : Fin n → ℝ := latticeTime
  have X := L.scaled hc t
  have Z := centered_grid L.gaussian L.centered L.covariance t
  have hcomp (i j : Fin n) : R h (c * |t i - t j|) ≤
      (1-ε)*(if i = j then 1 else 0)+ε*R h |t i - t j| := by
    by_cases hij : i = j
    · simp [hij,R_zero hh]
    simp only [hij, ↓reduceIte,mul_zero,zero_add]
    exact hs _ (latticeTime_sep hij).le
  have hm := compare_perturb X (normal_centered (Fin n)) Z
    (fun i ↦ by rw [sub_self,abs_zero,mul_zero,R_zero hh])
    (fun i ↦ by simp) (fun i ↦ by rw [sub_self,abs_zero,R_zero hh])
    (fun i j ↦ by split <;> norm_num) hC (hE n) he.1 he.2 hcomp
  rw [← orthant_law (gaussian_grid L.gaussian (fun i ↦ c*t i)).aemeasurable,normal_orthant] at hm
  refine le_trans (measureReal_mono ?_) hm
  intro ω hω i
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
  exact hω (c*t i) ⟨by unfold t latticeTime; positivity, by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by norm_num)) hc.le⟩

theorem LampertiLaw.rate_pos (hh : 0 < h) (hh' : h < 1)
    (hr : HasRate L.samples L.μ a) : 0 < a := by
  obtain ⟨b,q,hb,hq,hgrid⟩ := L.exponential_grid hh hh'
  have ht : Tendsto (fun n : ℕ ↦ b*n) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hb
  have hp := negMass_bounds
  have hn := Real.log_neg hp.1 hp.2
  refine lt_of_lt_of_le (show 0 < q*(-Real.log negMass)/b from div_pos (mul_pos hq (neg_pos.mpr hn)) hb)
    (ge_of_tendsto (hr.2.comp ht) ?_)
  filter_upwards [ht.eventually hr.1,eventually_gt_atTop (0:ℕ)] with n hv hn
  change q*(-Real.log negMass)/b ≤ -Real.log (survival L.samples L.μ (b*n)) / (b*n)
  have hc := Real.log_le_log hv (hgrid n)
  rw [Real.log_rpow (pow_pos hp.1 _),Real.log_pow] at hc
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = -(q*(n*Real.log negMass)) := by field_simp
    _ ≤ _ := neg_le_neg hc

theorem StationaryRates.positive {θ : ℝ → ℝ} (hθ : StationaryRates.{u} θ) :
    PositiveRates θ := by
  intro h hh
  obtain ⟨L,hr⟩ := hθ h hh
  exact L.rate_pos hh.1 hh.2 hr

#print axioms LampertiLaw.exponential_grid
#print axioms LampertiLaw.rate_pos
#print axioms StationaryRates.positive
end
end KiwiLean.P4b
