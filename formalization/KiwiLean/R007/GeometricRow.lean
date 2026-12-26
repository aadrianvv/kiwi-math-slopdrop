import KiwiLean.R007.GeometricGaussian
import KiwiLean.R007.BlockProduct
import KiwiLean.R404.ReservoirProductApproximation
/-! Genuine Fourier approximation for an arbitrary row of centered
partition coordinates; no Gaussian approximation or distributional
moment identity is assumed. The estimate applies directly to the
consecutive weighted block after variance normalization. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

def centeredStatistic {d:ℕ} (p:Fin d→unitInterval) (w:Fin d→ℝ) (x:Fin d→ℕ) : ℝ :=
  ∑i, w i*centeredGeo (p i) (x i)

theorem weighted_centered_characteristic {d:ℕ} (p:Fin d→unitInterval) (w:Fin d→ℝ) (t:ℝ) :
    (∫ x,phase (t*centeredStatistic p w x) ∂blockLaw p) = ∏i, geoCF (p i) (t*w i) := by
  have E (x:Fin d→ℕ) : phase (t*centeredStatistic p w x) =
      ∏i,phase ((t*w i)*centeredGeo (p i) (x i)) := by
    simp only [centeredStatistic,phase,mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
    apply prod_congr rfl; intro i _; simp only [mul_assoc]
  simp_rw [E]; exact integral_fintype_prod_eq_prod (μ:=fun i=>geometricMeasure (p i)) (fun i (n:ℕ)=>phase ((t*w i)*centeredGeo (p i) n))

theorem geoVar_nonneg (p:unitInterval) : 0≤geoVar p :=
  div_nonneg (sub_nonneg.mpr p.property.2) (sq_nonneg _)

theorem geoVar_lower (p:unitInterval) (hp:p≠0) : 1-(p:ℝ) ≤ geoVar p := by
  apply (le_div_iff₀ (sq_pos_of_pos (geoP_pos p hp))).mpr
  exact mul_le_of_le_one_right (sub_nonneg.mpr p.property.2)
    (pow_le_one₀ p.property.1 p.property.2)

theorem geoVar_upper (p:unitInterval) {δ:ℝ} (hd:0<δ) (hp:δ≤(p:ℝ)) :
    geoVar p ≤ 1/δ^2 := by
  have h := hd.trans_le hp
  unfold geoVar
  exact div_le_div₀ (by norm_num) (sub_le_self 1 p.property.1) (sq_pos_of_pos hd)
    (pow_le_pow_left₀ hd.le hp 2)

/-- Finite-row telescoping. Handles unbounded geometric laws via
their explicit absolute third moments. -/
theorem geometric_row_error {d:ℕ} (p:Fin d→unitInterval) (hp:∀i,p i≠0)
    (w:Fin d→ℝ) (t:ℝ) (hV:∀i, (t*w i)^2/2*geoVar (p i)≤1) :
    ‖(∫ x,phase (t*centeredStatistic p w x) ∂blockLaw p) -
      (Real.exp (-(∑i,(t*w i)^2/2*geoVar (p i))):ℂ)‖ ≤
      ∑i,((4+Real.exp 1)*|t*w i|^3*(7/(p i:ℝ)^3)+((t*w i)^2/2*geoVar (p i))^2) := by
  rw [weighted_centered_characteristic]
  exact KiwiLean.R404.gaussian_product_error Finset.univ _ _ _
    (fun i _=>geoCF_norm ..) (fun i _=>mul_nonneg (by positivity) (geoVar_nonneg _))
    (fun i _=>hV i) (fun i _=>geometric_gaussian_factor _ (hp i) _)

#print axioms weighted_centered_characteristic
#print axioms geometric_row_error
end KiwiLean.R007.BlockFourier
