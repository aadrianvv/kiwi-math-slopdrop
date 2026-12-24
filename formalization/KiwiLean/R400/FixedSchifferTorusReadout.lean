import KiwiLean.R400.FixedSchifferFourierModes
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The periodic coefficient hypothesis reconstructs actual spatial data

Use Mathlib's exact multivariate Fourier theorem on the unit
two-torus, then pull it back by z ↦ (Re z/L, Im z/L) modulo ℤ.
This identifies the genuine spatial function with the exact mode
series used by the small Beltrami solver. The only Fourier input
remaining for a given continuous torus function is an ℓ¹ estimate.
-/

namespace KiwiLean.R400.FixedSchifferTorusReadout

open Complex Set Filter
open scoped Topology lp
open FixedSchifferFourierNeumann FixedSchifferFourierCharacters FixedSchifferFourierModes
open UnitAddTorus
noncomputable section

def frequency : ModeIndex ≃ (Fin 2→ℤ) where
  toFun v := Fin.cons v.1 (Fin.cons v.2 Fin.elim0)
  invFun v := (v 0,v 1)
  left_inv _ := rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

def torusPoint (L : ℝ) (z : ℂ) : UnitAddTorus (Fin 2) :=
  Fin.cons ((z.re/L:ℝ):UnitAddCircle) (Fin.cons ((z.im/L:ℝ):UnitAddCircle) Fin.elim0)

theorem torus_mode {L : ℝ} (LNZ : L≠0) (n : ModeIndex) (z : ℂ) :
    mFourier (frequency n) (torusPoint L z)=mode (2*Real.pi/L) n z := by
  change (∏ i : Fin 2, fourier (frequency n i) (torusPoint L z i)) = _
  rw [Fin.prod_univ_two]
  change fourier n.1 ((z.re/L:ℝ):UnitAddCircle) *
    fourier n.2 ((z.im/L:ℝ):UnitAddCircle) = _
  rw [fourier_coe_apply,fourier_coe_apply,← exp_add,mode,phase_apply]
  congr 1
  push_cast
  simp only [div_one]
  field_simp [Complex.ofReal_ne_zero.2 LNZ]

def torusCoefficients (μ : C(UnitAddTorus (Fin 2),ℂ))
    (abs : Summable (fun n => ‖mFourierCoeff μ n‖)) : Coefficients ModeIndex :=
  ⟨fun n => mFourierCoeff μ (frequency n),by
    change Memℓp (fun n : ModeIndex => mFourierCoeff μ (frequency n)) 1
    simpa [Memℓp,Function.comp_def] using frequency.summable_iff.2 abs⟩

theorem torus_coefficients_norm (μ : C(UnitAddTorus (Fin 2),ℂ))
    (abs : Summable (fun n => ‖mFourierCoeff μ n‖)) :
    ‖torusCoefficients μ abs‖ = ∑' n, ‖mFourierCoeff μ n‖ := by
  rw [coefficient_norm]
  exact frequency.tsum_eq (fun n : Fin 2→ℤ => ‖mFourierCoeff μ n‖)

theorem readout_torus_coefficients (μ : C(UnitAddTorus (Fin 2),ℂ))
    (abs : Summable (fun n => ‖mFourierCoeff μ n‖)) {L : ℝ} (LNZ : L≠0) (z : ℂ) :
    evaluate (characterAt (2*Real.pi/L) z) (torusCoefficients μ abs)=μ (torusPoint L z) := by
  have sum := (hasSum_mFourier_series_apply_of_summable (f:=μ) abs.of_norm (torusPoint L z)).tsum_eq
  calc
    _ = ∑' n : ModeIndex, mFourierCoeff μ (frequency n)*mFourier (frequency n) (torusPoint L z) := by
      rw [evaluate_apply]
      apply tsum_congr
      intro n
      change mode (2*Real.pi/L) n z*mFourierCoeff μ (frequency n)=_
      rw [torus_mode LNZ,mul_comm]
    _ = ∑' n : Fin 2→ℤ, mFourierCoeff μ n • mFourier n (torusPoint L z) :=
      frequency.tsum_eq (fun n => mFourierCoeff μ n • mFourier n (torusPoint L z))
    _ = μ (torusPoint L z) := sum

end
end KiwiLean.R400.FixedSchifferTorusReadout
