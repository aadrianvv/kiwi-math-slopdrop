import KiwiLean.R398.GridMesh

/-! The exact relative error and limiting finite-combination formula
for the literal Euclidean diameter, conditional on the quantitative
polygon test. No boundary or non-strict arm event replaces diameter. -/

namespace KiwiLean.R398

open Filter MeasureTheory Real
open KiwiLean.R404.Triangular
open scoped Topology ENNReal
noncomputable section

namespace PolygonAsymptotic

variable {μ : Measure Config} (A : PolygonAsymptotic μ)

theorem gridError_mesh_bound {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (hb' : b ≤ 3) {n : ℕ}
    (hn : 2 ≤ n) (hamp : amplification n A.eta ≤ r^(A.eta/4)) :
    A.gridError n (n^2) (r/b) ≤ 2*A.error*(3:ℝ)^A.eta*r^(-(3*A.eta/4)) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hbase : 1 ≤ 2*(n:ℝ)^2 := by nlinarith
  have h₁ : 1 ≤ (2*(n:ℝ)^2)^(2*n) := one_le_pow₀ hbase
  have herror := A.error_nonneg
  have hs : 0 < r/b := div_pos hr hb
  have hcap : A.gridError n (n^2) (r/b) ≤ 2*A.error*amplification n A.eta*(r/b)^(-A.eta) := by
    unfold gridError amplification
    push_cast
    calc
      _ ≤ (2*(2*(n:ℝ)^2)^(2*n))*(A.error*((n:ℝ)^2)^(oneArmExponent+A.eta)*(r/b)^(-A.eta)) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have he : r^(A.eta/4)*(r/b)^(-A.eta) = r^(-(3*A.eta/4))*b^A.eta := by
    rw [Real.div_rpow hr.le hb.le,Real.rpow_neg hb.le,div_inv_eq_mul,← mul_assoc,← Real.rpow_add hr]
    congr 2
    ring
  calc
    _ ≤ _ := hcap
    _ ≤ 2*A.error*r^(A.eta/4)*(r/b)^(-A.eta) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hamp (by positivity)) (by positivity)
    _ = 2*A.error*r^(-(3*A.eta/4))*b^A.eta := by
      rw [mul_assoc,he,← mul_assoc]
    _ ≤ 2*A.error*r^(-(3*A.eta/4))*(3:ℝ)^A.eta :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le hb' A.eta_pos.le) (by positivity)
    _ = _ := by ring

variable [IsProbabilityMeasure μ]

/-- Sharp diameter prefactor and quantitative error, together with the
limit of its explicit finite threshold combinations. -/
theorem quantitative_diameter :
    ∃ c : ℝ, 0 < c ∧ Tendsto (A.gridCoeff) atTop (𝓝 c) ∧ Tendsto (scaledDiameter μ) atTop (𝓝 c) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |scaledDiameter μ r/c - 1| ≤ C*logLoss r := by
  obtain ⟨c,hc,hconv,hbounds⟩ := A.exists_prefactor
  have hK : 0 ≤ 2*A.error*(3:ℝ)^A.eta := by have := A.error_nonneg; positivity
  let δ := meshStep A.eta
  let K := 2*A.error*(3:ℝ)^A.eta
  let C₀ := 8*c*(4/δ^2)+4*K+1
  have hδ : 0 < δ := meshStep_pos A.eta_pos
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨c,hc,?_,hconv,C₀/c,by positivity,?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim : Tendsto (fun n : ℕ => 8*c/(n:ℝ)^2) atTop (𝓝 0) :=
      Filter.Tendsto.const_div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))) _
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hlim
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    simpa only [Real.dist_eq] using A.gridCoeff_error hc hn (hbounds n hn)
  · filter_upwards [eventually_mesh A.eta_pos,eventually_amplification A.eta_pos,
      eventually_mesh_resolution A.eta_pos,eventually_grid_ready (R := A.scale) A.eta_pos (by linarith [A.scale_ge_one]),
      eventually_power_le_logLoss (show 0 < 3*A.eta/4 by linarith [A.eta_pos])]
      with r hmesh hamp hres hready hpow
    obtain ⟨hr,_,_,hn,_,_,_⟩ := hmesh
    let n := angularMesh A.eta r
    have hp : 0 < r := zero_lt_one.trans_le hr
    have he := A.finiteScale_error hc hn (hbounds n hn) hready
    have h₁ : A.gridError n (n^2) r ≤ K*logLoss r := by
      have hh := A.gridError_mesh_bound hp (b := 1) zero_lt_one (by norm_num) hn hamp
      rw [div_one] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hpow hK)
    have h₂ : A.gridError n (n^2) (r/bump n) ≤ K*logLoss r :=
      (A.gridError_mesh_bound hp (bump_pos hn) (bump_le_three hn) hn hamp).trans
        (mul_le_mul_of_nonneg_left hpow hK)
    have h₃ : bump n ^ oneArmExponent * A.gridError n (n^2) (r/bump n) ≤ 3*K*logLoss r := by
      calc
        _ ≤ bump n^oneArmExponent * (K*logLoss r) :=
          mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg (bump_pos hn).le _)
        _ ≤ (3:ℝ)*(K*logLoss r) :=
          mul_le_mul_of_nonneg_right ((bump_power_le hn).trans (bump_le_three hn)) (mul_nonneg hK (sq_nonneg _))
        _ = _ := by ring
    have h₄ : 8*c/(n:ℝ)^2 ≤ (8*c*(4/δ^2))*logLoss r := by
      have hh := mul_le_mul_of_nonneg_left hres (show 0 ≤ 8*c by positivity)
      rw [← mul_assoc,← div_eq_mul_one_div] at hh
      exact hh
    have hh : |scaledDiameter μ r-c| ≤ C₀*logLoss r := by
      have hnon : 0 ≤ logLoss r := by unfold logLoss; positivity
      dsimp [C₀]
      linarith [show (8*c*(4/δ^2)+4*K+1)*logLoss r =
        (8*c*(4/δ^2))*logLoss r+ K*logLoss r+3*K*logLoss r+logLoss r by ring]
    rw [show scaledDiameter μ r/c-1 = (scaledDiameter μ r-c)/c by field_simp,
      abs_div,abs_of_pos hc]
    exact (div_le_div_of_nonneg_right hh hc.le).trans_eq (by ring)

end PolygonAsymptotic

/-- Apply the transfer to the named critical site law and the event
defined by the extended metric diameter (hence also the usual diameter
on finite clusters). This is conditional on the explicit polygon tests. -/
theorem critical_diameter_prefactor (A : PolygonAsymptotic criticalLaw) :
    ∃ c : ℝ, 0 < c ∧ Tendsto A.gridCoeff atTop (𝓝 c) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/c-1| ≤
          C*(log (log r)/log r)^2 := by
  obtain ⟨c,hc,hlim,_,C,hC,hh⟩ := A.quantitative_diameter
  refine ⟨c,hc,hlim,C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (0:ℝ)] with r h hr
  have he : {ω | ENNReal.ofReal r < euclideanDiameter ω} = diameterEvent r := by
    ext ω
    symm
    exact mem_diameterEvent (ω := ω) hr
  simpa only [he,scaledDiameter,oneArmExponent,logLoss] using h

end
end KiwiLean.R398
