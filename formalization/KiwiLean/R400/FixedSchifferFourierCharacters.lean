import KiwiLean.R400.FixedSchifferFourierNeumann
import Mathlib.Tactic.Ring

/-!
# Absolutely summable Fourier evaluation respects the actual convolution

Evaluation at a unit character is a continuous linear map on ℓ¹.
Reindex a single shift, and then commute evaluation with the
convergent shift-series defining convolution. This gives the exact
pointwise product needed to transport the solved coefficient
equation to the Beltrami equation in the source plane.
-/

namespace KiwiLean.R400.FixedSchifferFourierCharacters

open Complex Set Metric Function
open scoped lp
open FixedSchifferFourierNeumann
noncomputable section

variable {G : Type*} [AddCommGroup G]

structure UnitCharacter (G : Type*) [AddCommGroup G] where
  value : G→ℂ
  unit : ∀ i, ‖value i‖=1
  addition : ∀ i j, value (i+j)=value i*value j

def evaluate (χ : UnitCharacter G) : Coefficients G →L[ℂ] ℂ :=
  (lp.tsumCLM (α:=G) (𝕜:=ℂ) (E:=ℂ)).comp (multiplierCLM χ.value (fun i => (χ.unit i).le))

theorem evaluate_apply (χ : UnitCharacter G) (a : Coefficients G) :
    evaluate χ a=∑' i, χ.value i*a i := rfl

theorem coefficient_evaluation_summable (χ : UnitCharacter G) (a : Coefficients G) :
    Summable (fun i => χ.value i*a i) := by
  apply Summable.of_norm
  simpa only [norm_mul,χ.unit,one_mul] using summable_coefficient_norm a

theorem evaluate_shift (χ : UnitCharacter G) (j : G) (a : Coefficients G) :
    evaluate χ (coefficientShift j a)=χ.value j*evaluate χ a := by
  have abs := coefficient_evaluation_summable χ a
  have relabel : Summable (fun i : G => χ.value (i-j)*a (i-j)) :=
    (shiftIndex j).summable_iff.2 abs
  calc
    evaluate χ (coefficientShift j a) = ∑' i, χ.value j*(χ.value (i-j)*a (i-j)) := by
      rw [evaluate_apply]
      apply tsum_congr
      intro i
      change χ.value i*a (i-j) = _
      have split := χ.addition j (i-j)
      rw [show j+(i-j)=i by abel] at split
      rw [split,mul_assoc]
    _ = χ.value j*(∑' i, χ.value (i-j)*a (i-j)) :=
      relabel.tsum_mul_left _
    _ = χ.value j*evaluate χ a := by
      rw [evaluate_apply]
      congr 1
      exact (shiftIndex j).tsum_eq (fun i : G => χ.value i*a i)

theorem evaluate_convolution (χ : UnitCharacter G) (a b : Coefficients G) :
    evaluate χ (coefficientConvolution a b)=evaluate χ a*evaluate χ b := by
  calc
    evaluate χ (coefficientConvolution a b) =
        ∑' j, evaluate χ (a j • coefficientShift j b) :=
      (evaluate χ).map_tsum (summable_shift_terms a b)
    _ = ∑' j, (χ.value j*a j)*evaluate χ b := by
      apply tsum_congr
      intro j
      rw [map_smul,evaluate_shift,smul_eq_mul]
      ring
    _ = evaluate χ a*evaluate χ b := by
      rw [(coefficient_evaluation_summable χ a).tsum_mul_right,evaluate_apply χ a]

end
end KiwiLean.R400.FixedSchifferFourierCharacters
