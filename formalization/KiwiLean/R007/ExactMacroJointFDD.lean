import KiwiLean.R007.ExactMacroDirectionalCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
/-! Genuine finite joint weak convergence of the terminal mesh cuts,
count slopes and areas. The target covariance may be singular, including
the mandatory linear relations at the ends. No conditional independence
or invertibility is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped Topology RealInnerProductSpace Matrix

def vectorRecord {j d:ℕ}(p:Fin d→unitInterval)(v:Fin d→EuclideanSpace ℝ (Fin j))
    (z:Fin d→ℕ):EuclideanSpace ℝ (Fin j):=∑i,centeredGeo (p i) (z i) • v i

theorem vector_projection {j d:ℕ}(p:Fin d→unitInterval)(v:Fin d→EuclideanSpace ℝ (Fin j))
    (z:Fin d→ℕ)(t:EuclideanSpace ℝ (Fin j)):
    ⟪vectorRecord p v z,t⟫=centeredStatistic p (fun i=>⟪v i,t⟫) z:=by
  simp only [vectorRecord,centeredStatistic,sum_inner,real_inner_smul_left]
  exact sum_congr rfl fun _ _=>mul_comm ..

theorem terminal_joint_weak_limit {j:ℕ}{d:ℕ→ℕ}(p:∀n,Fin (d n)→unitInterval)
    (v:∀n,Fin (d n)→EuclideanSpace ℝ (Fin j))(S:Matrix (Fin j) (Fin j) ℝ)(ps:S.PosSemidef)
    (ε:ℕ→ℝ){δ A:ℝ}(dp:0<δ)(P:∀ᶠ n in atTop,∀i,δ≤(p n i:ℝ))
    (ep:∀n,0≤ε n)(H:∀ᶠ n in atTop,∀i,‖v n i‖≤ε n)(E:Tendsto ε atTop (𝓝 0))
    (mass:∀ᶠ n in atTop,(d n:ℝ)*(ε n)^2≤A)
    (cov:∀t:EuclideanSpace ℝ (Fin j),Tendsto
       (fun n=>rowVariance (p n) (fun i=>⟪v n i,t⟫)) atTop (𝓝 (t ⬝ᵥ S *ᵥ t))):
    TendstoInDistribution (fun n=>vectorRecord (p n) (v n)) atTop id
        (fun n=>blockLaw (p n)) (multivariateGaussian 0 S):=by
  apply TendstoInDistribution.of_tendsto_charFun (fun n=>(measurable_of_countable _).aemeasurable) measurable_id.aemeasurable
  intro t
  let η:=fun n=>ε n*‖t‖
  have hp(n):0≤η n:=mul_nonneg (ep n) (norm_nonneg t)
  have D:∀ᶠ n in atTop,∀i,|⟪v n i,t⟫|≤η n:=H.mono fun n hn i=>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hn i) (norm_nonneg _))
  have Z:Tendsto η atTop (𝓝 0):=by simpa only[zero_mul] using E.mul_const ‖t‖
  have A':∀ᶠ n in atTop,(d n:ℝ)*(η n)^2≤A*‖t‖^2:=by
    filter_upwards [mass] with n hn
    simpa only[η,mul_pow,←mul_assoc] using mul_le_mul_of_nonneg_right hn (sq_nonneg ‖t‖)
  have T:=diffuse_direction_char p (fun n i=>⟪v n i,t⟫) η dp P hp D Z A' (cov t)
  rw [Measure.map_id,charFun_multivariateGaussian ps]
  simp only[inner_zero_right,Complex.ofReal_zero,zero_mul,zero_sub]
  have C:(exp (-(t ⬝ᵥ S *ᵥ t)/2):ℂ)=Complex.exp (-((t ⬝ᵥ S *ᵥ t:ℝ):ℂ)/2):=by
    rw [Complex.ofReal_exp];push_cast;ring_nf
  rw [←neg_div,←C]
  apply T.congr
  intro n
  rw [charFun_apply,integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  apply integral_congr_ae;apply ae_of_all;intro z
  change phase _=phase ⟪vectorRecord (p n) (v n) z,t⟫
  rw [vector_projection]

#print axioms terminal_joint_weak_limit
end KiwiLean.R007.BlockFourier.MacroBridge


