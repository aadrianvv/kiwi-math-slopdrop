import KiwiLean.R404.Dec23BiasMeshProbability
import KiwiLean.R404.TriangularSubcriticalLargeTail
import KiwiLean.R404.TriangularSupercriticalLargeTail

/-! Literal reference-radius and two crossing inputs, independent of the vague limit. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
def referenceRadius (p : Set.Icc (0:ℝ) 1) : ℝ := |(p:ℝ)-1/2|^(-(4/3:ℝ))
def referenceParameter (p : Set.Icc (0:ℝ) 1) : ℝ := if (1/2:ℝ) ≤ p.val then 1 else -1

theorem referenceParameter_cases (p : Set.Icc (0:ℝ) 1) :
    referenceParameter p = 1 ∨ referenceParameter p = -1 := by
  unfold referenceParameter
  split <;> simp

theorem referenceRadius_ge_one (p : Set.Icc (0:ℝ) 1) (hp : (p:ℝ) ≠ 1/2) :
    1 ≤ referenceRadius p := by
  have H : 0 < |(p:ℝ)-1/2| := abs_pos.mpr (sub_ne_zero.mpr hp)
  have J : |(p:ℝ)-1/2| ≤ 1 := abs_le.mpr ⟨by linarith [p.property.1],by linarith [p.property.2]⟩
  simpa only [referenceRadius,Real.one_rpow] using
    Real.rpow_le_rpow_of_nonpos H J (by norm_num : -(4/3:ℝ) ≤ 0)

theorem probability_reference_eq (p : Set.Icc (0:ℝ) 1) :
    nearCriticalProbability (referenceParameter p) (referenceRadius p) = p := by
  have h : (referenceRadius p)^(-(3/4:ℝ)) = |(p:ℝ)-1/2| := by
    rw [referenceRadius,← Real.rpow_mul (abs_nonneg _),show (-(4/3:ℝ))*(-(3/4:ℝ))=1 by norm_num,
      Real.rpow_one]
  have E : (1/2:ℝ) + referenceParameter p * (referenceRadius p)^(-(3/4:ℝ)) = p.val := by
    rw [h,referenceParameter]
    split
    · rw [abs_of_nonneg (by linarith),one_mul]
      ring
    · rw [abs_of_nonpos (by linarith)]
      ring
  exact Subtype.ext (E ▸ nearCriticalProbability_eq (E.symm ▸ p.property))

def ReferenceRectangleInputs : Prop :=
  ∃ A B c : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < c ∧
    ∀ p : Set.Icc (0:ℝ) 1, (p:ℝ) ≠ 1/2 →
      SubcriticalTailInputs p (referenceRadius p) A B c ∨
      SupercriticalTailInputs p (referenceRadius p) A B c


end KiwiLean.R404.Triangular
end
