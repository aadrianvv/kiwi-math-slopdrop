import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
/-! Correct transpose normalization for a genuinely variable frozen metric.
The Gaussian is frozen at the integration/source point, NOT at the reader.
Both the center and the integration scale may move. No continuity of a
matrix square root is needed. The normalizer is the actual Gaussian mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real MeasureTheory Filter Set
open scoped Topology
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem ordinary_gaussian_integrable {a:ℝ} (ap:0<a):
    Integrable (fun z:E=>exp (-a*‖z‖^2)) volume:=by
  by_contra no
  have H:=GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=E) ap
  rw [integral_undef no] at H
  exact (rpow_pos_of_pos (div_pos pi_pos ap) _).ne' H.symm

def frozenDensityMass (G:E→E→ℝ) (x:E):ℝ:=∫z:E,exp (-G x z)

theorem true_frozen_mass (G:E→E→ℝ) (gc:Continuous G.uncurry)
    {a b:ℝ} (ap:0<a) (bp:0<b) (ell:∀x z, a*‖z‖^2≤G x z)
    (hi:∀x z,G x z≤b*‖z‖^2):
    Continuous (frozenDensityMass G) ∧
    ∀x:E, (π/b)^((Module.finrank ℝ E:ℝ)/2)≤frozenDensityMass G x :=by
  have im:=ordinary_gaussian_integrable (E:=E) ap
  have con (y:E):Continuous (fun z:E=>exp (-G y z)):=
    (gc.comp (continuous_const.prodMk continuous_id)).neg.rexp
  have low (x z:E):‖exp (-G x z)‖≤exp (-a*‖z‖^2):=by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
    linarith [ell x z]
  have ix (x:E):Integrable (fun z:E=>exp (-G x z)) volume:=im.mono' (con x).aestronglyMeasurable
    (Eventually.of_forall (low x))
  constructor
  · rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_integral_filter_of_dominated_convergence (fun z:E=>exp (-a*‖z‖^2))
    · exact Eventually.of_forall (fun y=>(con y).aestronglyMeasurable)
    · exact Eventually.of_forall (fun y=>Eventually.of_forall (low y))
    · exact im
    · exact Eventually.of_forall (fun z=>((gc.comp (continuous_id.prodMk continuous_const)).neg.rexp).continuousAt)
  · intro x
    rw [←GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=E) bp]
    apply integral_mono (ordinary_gaussian_integrable bp) (ix x)
    intro z
    rw [exp_le_exp]
    linarith [hi x z]

theorem moving_source_frozen_approximation (G:E→E→ℝ) (gc:Continuous G.uncurry)
    {a b:ℝ} (ap:0<a) (bp:0<b) (ell:∀x z, a*‖z‖^2≤G x z)
    (hi:∀x z,G x z≤b*‖z‖^2) (F:E→ℝ) (fc:Continuous F) {C:ℝ} (bound:∀x,|F x|≤C)
    (x:ℕ→E) (ρ:ℕ→ℝ) (o:E) (xl:Tendsto x atTop (𝓝 o)) (rl:Tendsto ρ atTop (𝓝 0)):
    Tendsto (fun n=>∫z:E,(F (x n+ρ n • z)/frozenDensityMass G (x n+ρ n • z))*
      exp (-G (x n+ρ n • z) z)) atTop (𝓝 (F o)):=by
  obtain ⟨zc,lb⟩:=true_frozen_mass G gc ap bp ell hi
  let m:ℝ:=(π/b)^((Module.finrank ℝ E:ℝ)/2)
  have mp:0<m:=rpow_pos_of_pos (div_pos pi_pos bp) _
  have zp(y:E):0<frozenDensityMass G y:=mp.trans_le (lb y)
  let A:=fun y=>F y / frozenDensityMass G y
  have ac:Continuous A:=fc.div zc (fun y=>(zp y).ne')
  have ab(y:E):|A y|≤C/m:=by
    rw [show |A y|=|F y|/frozenDensityMass G y by rw [abs_div,abs_of_pos (zp y)]]
    exact (div_le_div_of_nonneg_right (bound y) (zp y).le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans (bound y)) mp (lb y))
  have kernel:Continuous (fun p:E×E=>A p.1*exp (-G p.1 p.2)):=
    (ac.comp continuous_fst).mul gc.neg.rexp
  have mass:(∫z:E,A o*exp (-G o z))=F o:=by
    rw [integral_const_mul]
    change (F o/frozenDensityMass G o)*frozenDensityMass G o=F o
    exact div_mul_cancel₀ _ (zp o).ne'
  rw [←mass]
  apply tendsto_integral_of_dominated_convergence (fun z:E=>(C/m)*exp (-a*‖z‖^2))
  · intro n
    exact (kernel.comp ((continuous_const.add (continuous_const.smul continuous_id)).prodMk continuous_id)).aestronglyMeasurable
  · exact (ordinary_gaussian_integrable ap).const_mul _
  · intro n
    exact Eventually.of_forall fun z=>by
      let y:=x n+ρ n • z
      change ‖A y*exp (-G y z)‖≤_
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
      apply mul_le_mul (ab y) (exp_le_exp.mpr (by linarith [ell y z])) (exp_pos _).le
        ((abs_nonneg _).trans (ab y))
  · exact Eventually.of_forall fun z=>by
      have l:Tendsto (fun n=>x n+ρ n • z) atTop (𝓝 o):=by simpa only [zero_smul,add_zero] using xl.add (rl.smul_const z)
      exact (kernel.tendsto (o,z)).comp (l.prodMk_nhds tendsto_const_nhds)

#print axioms true_frozen_mass
#print axioms moving_source_frozen_approximation
end KiwiLean.S0003
