import KiwiLean.R400.FixedSchifferFourierCharacters
import KiwiLean.R400.FixedSchifferWirtinger
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# Actual two-dimensional Fourier modes and their Wirtinger multipliers

For the character exp(i d (n₁ Re z + n₂ Im z)), the z symbol is
(d/2)(n₂+i n₁) and the conjugate-linear symbol is (d/2)(−n₂+i n₁).
They have equal norms. Away from the zero mode the latter has norm
at least d/2, so dividing the coefficients by it is bounded.
-/

namespace KiwiLean.R400.FixedSchifferFourierModes

open Complex Set Metric Function
open scoped Topology ComplexConjugate
open FixedSchifferStraighteningControl FixedSchifferWirtinger FixedSchifferFourierCharacters
noncomputable section

abbrev ModeIndex := ℤ × ℤ

def phaseReal (d : ℝ) (n : ModeIndex) : ℂ→L[ℝ]ℝ :=
  (d*(n.1:ℝ)) • reCLM + (d*(n.2:ℝ)) • imCLM

def phase (d : ℝ) (n : ModeIndex) : ℂ→L[ℝ]ℂ :=
  I • Complex.ofRealCLM.comp (phaseReal d n)

theorem phase_apply (d : ℝ) (n : ModeIndex) (z : ℂ) :
    phase d n z=I*((d*((n.1:ℝ)*z.re+(n.2:ℝ)*z.im):ℝ):ℂ) := by
  unfold phase phaseReal
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ofRealCLM_apply,
    add_apply,reCLM_apply,imCLM_apply,smul_eq_mul,ofReal_add,ofReal_mul]
  ring

def mode (d : ℝ) (n : ModeIndex) (z : ℂ) : ℂ := exp (phase d n z)

@[simp] theorem norm_mode (d : ℝ) (n : ModeIndex) (z : ℂ) : ‖mode d n z‖=1 := by
  rw [mode,norm_exp,phase_apply]
  simp

theorem mode_zero (d : ℝ) (z : ℂ) : mode d 0 z=1 := by simp [mode,phase_apply]

theorem mode_index_add (d : ℝ) (n m : ModeIndex) (z : ℂ) :
    mode d (n+m) z=mode d n z*mode d m z := by
  simp only [mode,← exp_add,phase_apply,Prod.fst_add,Prod.snd_add,Int.cast_add]
  congr 1
  push_cast
  ring

def characterAt (d : ℝ) (z : ℂ) : UnitCharacter ModeIndex :=
  ⟨fun n => mode d n z,fun n => norm_mode d n z,fun n m => mode_index_add d n m z⟩

def symbolZ (d : ℝ) (n : ModeIndex) : ℂ := ((d/2:ℝ):ℂ)*⟨(n.2:ℝ),(n.1:ℝ)⟩
def symbolBar (d : ℝ) (n : ModeIndex) : ℂ := ((d/2:ℝ):ℂ)*⟨-(n.2:ℝ),(n.1:ℝ)⟩

theorem symbols_equal_norm (d : ℝ) (n : ModeIndex) : ‖symbolZ d n‖=‖symbolBar d n‖ := by
  have eq : symbolBar d n = -(conj (symbolZ d n)) := by
    rw [symbolBar,symbolZ,map_mul,conj_ofReal,← mul_neg]
    congr 1
    exact Complex.ext (by simp) (by simp)
  rw [eq,norm_neg,norm_conj]

theorem symbolBar_zero (d : ℝ) : symbolBar d 0=0 := by
  have base : (⟨-((0:ModeIndex).2:ℝ),((0:ModeIndex).1:ℝ)⟩:ℂ)=0 :=
    Complex.ext (by simp) (by simp)
  rw [symbolBar,base,mul_zero]

private theorem int_cast_abs_ge_one {k : ℤ} (h : k≠0) : (1:ℝ)≤|(k:ℝ)| := by
  have bound : (1:ℤ)≤|k| := by
    by_cases h' : 0≤k
    · rw [abs_of_nonneg h']
      omega
    · rw [abs_of_neg (lt_of_not_ge h')]
      omega
  exact_mod_cast bound

theorem symbolBar_lower {d : ℝ} (dp : 0<d) {n : ModeIndex} (nn : n≠0) :
    d/2≤‖symbolBar d n‖ := by
  let c : ℂ := ⟨-(n.2:ℝ),(n.1:ℝ)⟩
  have base : 1≤‖c‖ := by
    by_cases first : n.1=0
    · have second : n.2≠0 := fun e => nn (Prod.ext first e)
      have abs : (1:ℝ)≤|(n.2:ℝ)| := int_cast_abs_ge_one second
      exact abs.trans (by simpa [c] using abs_re_le_norm c)
    · have abs : (1:ℝ)≤|(n.1:ℝ)| := int_cast_abs_ge_one first
      exact abs.trans (by simpa [c] using abs_im_le_norm c)
  change d/2≤‖((d/2:ℝ):ℂ)*c‖
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<d/2)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left base (by positivity : 0≤d/2)

def modeMultiplier (d : ℝ) (n : ModeIndex) : ℂ :=
  if n=0 then 0 else symbolZ d n/symbolBar d n

theorem modeMultiplier_norm (d : ℝ) (n : ModeIndex) : ‖modeMultiplier d n‖≤1 := by
  by_cases zero : n=0
  · simp [modeMultiplier,zero]
  · rw [modeMultiplier,ite_eq_right zero,norm_div,symbols_equal_norm]
    exact div_self_le_one _

private theorem mode_deriv_scalar_phase (d : ℝ) (n : ModeIndex) (z : ℂ) :
    HasFDerivAt (mode d n) (mode d n z • phase d n) z := by
  have de := (Complex.hasDerivAt_exp (phase d n z)).hasFDerivAt.restrictScalars ℝ
  have comp := de.comp z (phase d n).hasFDerivAt
  have exactMap :
      ((ContinuousLinearMap.toSpanSingleton ℂ (exp (phase d n z))).restrictScalars ℝ).comp
          (phase d n) = mode d n z • phase d n := by
    apply ContinuousLinearMap.ext
    intro u
    change phase d n u * exp (phase d n z)=exp (phase d n z)*phase d n u
    exact mul_comm _ _
  rw [exactMap] at comp
  exact comp

private theorem phase_z (d : ℝ) (n : ModeIndex) : wirtinger (phase d n)=symbolZ d n := by
  simp only [wirtinger,phase_apply,symbolZ,one_re,one_im,I_re,I_im,mul_zero,add_zero,mul_one,
    zero_add,ofReal_mul,mk_eq_add_mul_I]
  push_cast
  ring_nf
  rw [I_sq]
  ring

private theorem phase_bar (d : ℝ) (n : ModeIndex) : wirtingerBar (phase d n)=symbolBar d n := by
  simp only [wirtingerBar,phase_apply,symbolBar,one_re,one_im,I_re,I_im,mul_zero,add_zero,mul_one,
    zero_add,ofReal_mul,mk_eq_add_mul_I]
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem mode_deriv (d : ℝ) (n : ModeIndex) (z : ℂ) :
    HasFDerivAt (mode d n)
      (fromWirtinger (mode d n z*symbolZ d n) (mode d n z*symbolBar d n)) z := by
  apply (mode_deriv_scalar_phase d n z).congr_fderiv
  have p := fromWirtinger_eq (phase d n)
  rw [phase_z,phase_bar] at p
  rw [← p]
  apply ContinuousLinearMap.ext
  intro u
  simp only [smul_apply,smul_eq_mul,fromWirtinger_apply]
  ring

end
end KiwiLean.R400.FixedSchifferFourierModes
