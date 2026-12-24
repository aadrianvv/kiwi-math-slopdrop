import KiwiLean.R007.ChargeKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
/-! Evaluates the shifted Gaussian profile and transfers a genuine
weighted-geometric central limit to *all* moving near-center targets,
not only the exact mean. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

def shiftedProfile (ξ z:ℝ) : ℝ := (phase (ξ*z)*(Real.exp (-(z^2/2)):ℂ)).re

theorem integral_shiftedProfile (ξ:ℝ) :
    (∫ z,shiftedProfile ξ z)=Real.sqrt (2*Real.pi)*Real.exp (-ξ^2/2) := by
  let b : ℂ := 1/2
  have hb : 0 < b.re := by norm_num [b,Complex.div_re]
  have F := fourierIntegral_gaussian hb (ξ:ℂ)
  have f (z:ℝ) : Complex.exp (Complex.I*(ξ:ℂ)*(z:ℂ))*Complex.exp (-b*(z:ℂ)^2)
      = phase (ξ*z)*(Real.exp (-(z^2/2)):ℂ) := by
    unfold phase; rw [Complex.ofReal_exp];congr 1
    · congr 1; push_cast; ring
    · congr 1; dsimp [b]; push_cast; ring
  have R : ((Real.pi:ℂ)/b)^(1/2:ℂ) = (Real.sqrt (2*Real.pi):ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    congr 1
    · dsimp [b];push_cast; ring
    · norm_num
  have R' : -(ξ:ℂ)^2/(4*b)=((-ξ^2/2:ℝ):ℂ) := by dsimp [b];push_cast;ring
  simp_rw [f] at F
  rw [R,R',←Complex.ofReal_exp,←Complex.ofReal_mul] at F
  let G := fun z:ℝ => phase (ξ*z)*(Real.exp (-(z^2/2)):ℂ)
  have H : Integrable G := by
    apply (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).mono'
    · unfold G phase;fun_prop
    · apply ae_of_all;intro z
      simp only [G,norm_mul,norm_phase,one_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr; linarith
  exact (integral_re H).trans (congrArg Complex.re F)

theorem shifted_atom_characteristic {d:ℕ→ℕ} (b n:ℕ→ℕ) (p:∀k,Fin (d k)→unitInterval) (s:ℕ→ℝ)
    {ξ:ℝ} (hd:Tendsto (fun k=>(chargeMean (b k) (p k)-(n k:ℝ))/s k) atTop (𝓝 ξ))
    (hc:∀t,Tendsto (fun k=>∫ x,phase (t*centeredStatistic (p k)
      (fun i=>((b k:ℝ)+i.val)/s k) x) ∂blockLaw (p k))
      atTop (𝓝 (Real.exp (-(t^2/2)):ℂ))) (t:ℝ) :
    Tendsto (fun k=>(atomIntegrand (chargeLaw (b k) (p k)) (n k) (t/s k)).re) atTop
      (𝓝 (shiftedProfile ξ t)) := by
  simp_rw [atom_centered]
  have C : Continuous phase := by unfold phase;fun_prop
  have ht := C.continuousAt.tendsto.comp (hd.const_mul t)
  have H := Complex.continuous_re.continuousAt.tendsto.comp (ht.mul (hc t))
  simpa only [Function.comp_def,shiftedProfile,mul_comm t ξ] using H

#print axioms integral_shiftedProfile
#print axioms shifted_atom_characteristic
end KiwiLean.R007.BlockFourier
