import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite principal projections of a triangular fast-slow covariance block:
explicit elimination, with no infinite singular value decomposition. -/
namespace KiwiLean.P4a
open Matrix
noncomputable section

variable {ι : Type} [DecidableEq ι]

def triangular (f d : ι → ℝ) (a : ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  fromBlocks (diagonal f) 0 (of fun _ ↦ d) (of fun _ _ ↦ a)

def arrow (f p q : ι → ℝ) (a : ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  fromBlocks (diagonal f) (of fun i _ ↦ p i) (of fun _ ↦ q) (of fun _ _ ↦ a)

variable [Fintype ι]

theorem triangular_det (f d : ι → ℝ) (a : ℝ) :
    (triangular f d a).det = (∏ i, f i) * a := by
  rw [triangular,det_fromBlocks_zero₁₂,det_diagonal,det_unique,of_apply]

theorem triangular_pair (f d : ι → ℝ) (a : ℝ) (g e : ι → ℝ) (b : ℝ) :
    triangular f d a * (triangular g e b)ᵀ =
      arrow (fun i ↦ f i*g i) (fun i ↦ f i*e i) (fun i ↦ d i*g i)
        ((∑ i, d i*e i) + a*b) := by
  unfold triangular arrow
  rw [fromBlocks_transpose,fromBlocks_multiply]
  simp only [diagonal_transpose,transpose_zero,Matrix.mul_zero,Matrix.zero_mul,add_zero,
    diagonal_mul_diagonal,fromBlocks_inj]
  refine ⟨trivial,?_,?_,?_⟩
  · ext i j; simp [diagonal_mul]
  · ext i j; simp [mul_diagonal]
  · ext i j; simp [Matrix.mul_apply]

theorem triangular_scale (f d : ι → ℝ) (a : ℝ) (g : ι → ℝ) (b : ℝ) :
    triangular f d a * triangular g 0 b =
      triangular (fun i ↦ f i*g i) (fun i ↦ d i*g i) (a*b) := by
  unfold triangular
  rw [fromBlocks_multiply]
  change fromBlocks (_ + 0 * (0 : Matrix Unit ι ℝ)) _ (_ + _ * (0 : Matrix Unit ι ℝ)) _ = _
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,diagonal_mul_diagonal,fromBlocks_inj]
  refine ⟨trivial,trivial,?_,?_⟩
  · ext i j; simp [mul_diagonal]
  · ext i j; simp [Matrix.mul_apply]

theorem innovation_arrow (f d : ι → ℝ) (a : ℝ) :
    1 - triangular f d a * (triangular f d a)ᵀ =
      arrow (fun i ↦ 1 - (f i)^2) (fun i ↦ -(d i*f i)) (fun i ↦ -(d i*f i))
        (1 - a^2 - ∑ i, (d i)^2) := by
  rw [triangular_pair]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · by_cases h : i = j <;> simp [arrow,one_apply,h,sq]
  · simp [arrow,one_apply,mul_comm]
  · simp [arrow,one_apply]
  · simp [arrow,one_apply,sq]
    ring

def pivot (f d : ι → ℝ) (a : ℝ) :=
  1 - a^2 - ∑ i, (d i)^2/(1 - (f i)^2)

def eliminator (f d : ι → ℝ) : ι → ℝ :=
  fun i ↦ -(d i*f i)/(1 - (f i)^2)

theorem innovation_ldl (f d : ι → ℝ) (a : ℝ) (hf : ∀ i, 0 < 1 - (f i)^2) :
    1 - triangular f d a * (triangular f d a)ᵀ =
      triangular 1 (eliminator f d) 1 *
        triangular (fun i ↦ 1 - (f i)^2) 0 (pivot f d a) *
        (triangular 1 (eliminator f d) 1)ᵀ := by
  have he (i : ι) : eliminator f d i * (1 - (f i)^2) = -(d i*f i) :=
    div_mul_cancel₀ _ (hf i).ne'
  rw [innovation_arrow,triangular_scale,triangular_pair]
  simp only [Pi.one_apply,one_mul,mul_one,he]
  have hsum : (∑ i, (d i)^2/(1 - (f i)^2)) =
      (∑ i, (d i)^2) + ∑ i, -(d i*f i)*eliminator f d i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := hf i
    unfold eliminator
    field_simp
    ring
  congr 1
  · funext i; exact ((mul_comm _ _).trans (he i)).symm
  · unfold pivot
    rw [hsum]
    ring

theorem innovation_det (f d : ι → ℝ) (a : ℝ) (hf : ∀ i, 0 < 1 - (f i)^2) :
    (1 - triangular f d a * (triangular f d a)ᵀ).det =
      (∏ i, (1 - (f i)^2)) * pivot f d a := by
  rw [innovation_ldl f d a hf,det_mul,det_mul,det_transpose,triangular_det,triangular_det]
  simp

#print axioms innovation_ldl
#print axioms innovation_det
end
end KiwiLean.P4a
