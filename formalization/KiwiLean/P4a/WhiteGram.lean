import KiwiLean.P4a.ProjectedPositive
import KiwiLean.P4a.ShiftPairing

/-! The projected matrix is exactly the Gram matrix between the future
and initial causal kernels, including all omitted drivers in the slow row. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real Matrix
noncomputable section

def CrossKernel (f g : ℕ → ℝ → ℝ) (t x : ℝ) : Prop :=
  ∃ v : ℕ → ℝ, (∀ n, Pairing (fun u ↦ f n (u+t)) (g n) (v n)) ∧ HasSum v x

theorem CrossKernel.single {f g : ℕ → ℝ → ℝ} {t x : ℝ} (i : ℕ)
    (hi : Pairing (fun u ↦ f i (u+t)) (g i) x)
    (hz : ∀ n, n ≠ i → Pairing (fun u ↦ f n (u+t)) (g n) 0) : CrossKernel f g t x := by
  refine ⟨_,?_,hasSum_ite_eq i x⟩
  intro n
  by_cases hn : n = i
  · subst n
    simpa using hi
  · simpa [hn] using hz n hn

theorem CrossKernel.hasSum {f g : ℕ → ℝ → ℝ} {t x : ℝ} (hh : CrossKernel f g t x) :
    HasSum (fun n ↦ ∫ u in Ioi (0 : ℝ), f n (u+t) * g n u) x := by
  obtain ⟨v,hv,hs⟩ := hh
  have he : (fun n ↦ ∫ u in Ioi (0 : ℝ), f n (u+t) * g n u) = v :=
    funext fun n ↦ (hv n).value
  rwa [he]

def white (H a w : ℝ) (s : Finset ℕ) : (↥s ⊕ Unit) → ℕ → ℝ → ℝ
  | .inl i => fun n ↦ if n = i.val then impulse (rate H n) else fun _ ↦ 0
  | .inr _ => fun n u ↦ (√(residualVar H a w))⁻¹ *
      residualPulse a (rate H n) (amplitude H a w n) u

variable {H a w : ℝ}

theorem projected_gram (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w)
    (t : ℝ) (s : Finset ℕ) (i j : ↥s ⊕ Unit) :
    CrossKernel (white H a w s i) (white H a w s j) t (projected H a w t s i j) := by
  have hl (n : ℕ) := ha'.trans_lt (rate_gt_one h₁ n)
  rcases i with i|i <;> rcases j with j|j
  · rw [projected,triangular,fromBlocks_apply₁₁,diagonal_apply]
    apply CrossKernel.single i.val
    · by_cases he : i = j
      · subst j
        simpa [white,fastDiag] using shift_fast_fast (ha.trans (hl i.val)) t
      · have hj : i.val ≠ j.val := fun h ↦ he (Subtype.ext h)
        simp only [white,he,hj,ite_false,ite_true]
        exact Pairing.right_zero _
    · intro n hn
      simp only [white,hn,ite_false]
      exact Pairing.left_zero _
  · rw [projected,triangular,fromBlocks_apply₁₂,Matrix.zero_apply]
    apply CrossKernel.single i.val
    · simp only [white,ite_true]
      exact shift_fast_slow ha (hl i.val) _ _ _
    · intro n hn
      simp only [white,hn,ite_false]
      exact Pairing.left_zero _
  · rw [projected,triangular,fromBlocks_apply₂₁,of_apply,normalizedRow,div_eq_inv_mul]
    apply CrossKernel.single j.val
    · simp only [white,ite_true]
      exact shift_slow_fast ha (hl j.val) _ _ _
    · intro n hn
      simp only [white,hn,ite_false]
      exact Pairing.right_zero _
  · rw [projected,triangular,fromBlocks_apply₂₂,of_apply]
    exact ⟨_,fun n ↦ shift_slow_slow ha (hl n) _ _ _,scaled_pulse_sum h₀ h₁ ha ha' hw t⟩

theorem projected_zero (H a w : ℝ) (s : Finset ℕ) : projected H a w 0 s = 1 := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [projected,triangular,fastDiag,normalizedRow,rowCoeff,overlap,one_apply]

theorem white_orthonormal (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w)
    (s : Finset ℕ) (i j : ↥s ⊕ Unit) :
    CrossKernel (white H a w s i) (white H a w s j) 0 (if i = j then 1 else 0) := by
  simpa only [projected_zero,one_apply] using projected_gram h₀ h₁ ha ha' hw 0 s i j

#print axioms projected_gram
#print axioms white_orthonormal
end
end KiwiLean.P4a
