import KiwiLean.P4a.TriangularFactor
import KiwiLean.P4a.FastProducts
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A uniform determinant minorant for the joint covariance of any finite
projection of one whitened fast-slow block at times 0 and t>0. -/
namespace KiwiLean.P4a
open Matrix Real Finset
noncomputable section

def projected (H a w t : ℝ) (s : Finset ℕ) :=
  triangular (fun i : ↥s ↦ fastDiag H t i) (fun i ↦ normalizedRow H a w t i) (exp (-a*t))

def joint {ι : Type} [DecidableEq ι] (A : Matrix ι ι ℝ) :=
  fromBlocks 1 Aᵀ A 1

variable {H a w t : ℝ}

theorem projected_det (h₁ : H < 1) (ht : 0 < t) (a w : ℝ) (s : Finset ℕ) :
    (joint (projected H a w t s)).det =
      (∏ i ∈ s, (1 - (fastDiag H t i)^2)) *
        (1 - exp (-a*t)^2 - ∑ i ∈ s, schurCost H a w t i) := by
  have hf (i : ↥s) : 0 < 1 - (fastDiag H t i)^2 :=
    decay_gap (zero_lt_one.trans (rate_gt_one h₁ i)) ht
  rw [joint,det_fromBlocks_one₁₁,projected,innovation_det _ _ _ hf,pivot]
  have hp := Finset.prod_attach s (fun i ↦ 1 - (fastDiag H t i)^2)
  have hc := Finset.sum_attach s (schurCost H a w t)
  exact congrArg₂ (· * ·) hp (congrArg (fun z ↦ 1 - exp (-a*t)^2 - z) hc)

theorem projected_det_uniform (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Finset ℕ, c ≤ (joint (projected H a w t s)).det := by
  obtain ⟨p,hp,hf⟩ := fast_product h₁ ht
  obtain ⟨hs,hb⟩ := schur_budget h₀ h₁ ha ha' hw ht
  refine ⟨_,mul_pos hp (sub_pos.mpr hb),?_⟩
  intro s
  rw [projected_det h₁ ht]
  exact mul_le_mul (hf s) (sub_le_sub_left
    (hs.sum_le_tsum s (fun i _ ↦ schurCost_nonneg h₁ ht a w i)) _)
      (sub_pos.mpr hb).le (hp.trans_le (hf s)).le

theorem two_family_det (h₀ : 1/2 < H) (h₁ : H < 1) (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ s u : Finset ℕ,
      c ≤ (fromBlocks (joint (projected H H (1/2) t s)) 0 0
        (joint (projected H (1-H) H t u))).det := by
  have hh : 0 < H := by linarith
  obtain ⟨p,hp,hf⟩ := projected_det_uniform h₀ h₁ hh h₁.le (show (0:ℝ) < 1/2 by norm_num) ht
  obtain ⟨q,hq,hg⟩ := projected_det_uniform h₀ h₁ (sub_pos.mpr h₁) (by linarith) hh ht
  refine ⟨_,mul_pos hp hq,?_⟩
  intro s u
  rw [det_fromBlocks_zero₂₁]
  exact mul_le_mul (hf s) (hg u) hq.le (hp.trans_le (hf s)).le

#print axioms projected_det_uniform
#print axioms two_family_det
end
end KiwiLean.P4a
