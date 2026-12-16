import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite maximum principle for the occupancy test

No spectral or inverse sign conditions are assumed. The operator is
invertible by the elementary minimum principle and finite dimension.
The same principle will be used on its discrete derivative.
-/

set_option autoImplicit false

open Set Finset
noncomputable section
namespace KiwiLean.R552

variable {I : Type*}

def triOp (p n : I → I) (c a b : I → ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun f i := c i * f i + a i * (f i - f (n i)) + b i * (f i - f (p i))
  map_add' f g := by
    funext i
    change c i * (f i + g i) + a i * ((f i + g i) - (f (n i) + g (n i))) +
      b i * ((f i + g i) - (f (p i) + g (p i))) = _
    simp only [Pi.add_apply]
    ring
  map_smul' z f := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    ring

variable [Fintype I] {p n : I → I} {c a b : I → ℝ}

/-- The inverse is positive. Weaker, nonstrict positivity is needed to
prove injectivity for homogeneous solutions. -/
theorem triOp_nonneg (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {f : I → ℝ} (hf : ∀ i, 0 ≤ triOp p n c a b f i) : ∀ i, 0 ≤ f i := by
  intro i
  classical
  by_contra hn
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset I) f ⟨i,Finset.mem_univ _⟩
  have hj' := (hj i (Finset.mem_univ i)).trans_lt (lt_of_not_ge hn)
  have he := hf j
  change 0 ≤ c j * f j + a j * (f j - f (n j)) + b j * (f j - f (p j)) at he
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (ha j) (sub_nonpos.mpr (hj (n j) (Finset.mem_univ _)))
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (hb j) (sub_nonpos.mpr (hj (p j) (Finset.mem_univ _)))
  exact (not_lt_of_ge he) (by linarith [mul_neg_of_pos_of_neg (hc j) hj'])

theorem triOp_pos (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {f : I → ℝ} (hf : ∀ i, 0 < triOp p n c a b f i) : ∀ i, 0 < f i := by
  have h := triOp_nonneg hc ha hb (fun i => (hf i).le)
  intro i
  by_contra hn
  have he : f i = 0 := le_antisymm (le_of_not_gt hn) (h i)
  have hp := hf i
  change 0 < c i * f i + a i * (f i - f (n i)) + b i * (f i - f (p i)) at hp
  rw [he, mul_zero,zero_add,zero_sub,zero_sub] at hp
  exact (not_lt_of_ge
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (ha i) (neg_nonpos.mpr (h _)))
      (mul_nonpos_of_nonneg_of_nonpos (hb i) (neg_nonpos.mpr (h _))))) hp

theorem triOp_surjective (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Function.Surjective (triOp p n c a b) := by
  apply (LinearMap.injective_iff_surjective (f := triOp p n c a b)).mp
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  have he : triOp p n c a b f = 0 := hf
  have hf' : triOp p n c a b (-f) = 0 := by simp [he]
  have h₁ := triOp_nonneg (p := p) (n := n) hc ha hb (f := f) (fun i => by simp [he])
  have h₂ := triOp_nonneg (p := p) (n := n) hc ha hb (f := -f) (fun i => by simp [hf'])
  funext i
  exact le_antisymm (neg_nonneg.mp (h₂ i)) (h₁ i)

end KiwiLean.R552
