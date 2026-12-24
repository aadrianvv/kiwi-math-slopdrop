import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Transport of the homogeneous block estimate to a larger Hilbert
space by zero extension. The empty product is handled separately. -/
namespace KiwiLean.P4a.Perron
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {e : E →ₗᵢ[ℝ] F} {p : F →L[ℝ] E}

def pad (e : E →ₗᵢ[ℝ] F) (p : F →L[ℝ] E) (A : E →L[ℝ] E) : F →L[ℝ] F :=
  e.toContinuousLinearMap.comp (A.comp p)

theorem pad_apply (A : E →L[ℝ] E) (w : F) : pad e p A w = e (A (p w)) := rfl

theorem pad_smul (A : E →L[ℝ] E) (c : ℝ) :
    c • pad e p A = pad e p (c • A) := by
  apply ContinuousLinearMap.ext
  intro w
  rw [_root_.smul_apply,pad_apply,pad_apply,_root_.smul_apply,map_smul]

theorem retract (he : ∀ v w, ⟪e v,w⟫ = ⟪v,p w⟫) (x : E) : p (e x) = x := by
  apply ext_inner_left ℝ
  intro y
  rw [← he,e.inner_map_map]

theorem pad_pow_apply (he : ∀ v w, ⟪e v,w⟫ = ⟪v,p w⟫)
    (A : E →L[ℝ] E) {n : ℕ} (hn : 0 < n) (w : F) :
    ((pad e p A)^n) w = e ((A^n) (p w)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · rw [hz,pow_one,pow_one,pad_apply]
    rw [pow_succ',pow_succ']
    change e (A (p (((pad e p A)^n) w))) = e (A ((A^n) (p w)))
    rw [ih (Nat.pos_of_ne_zero hz),retract he]

theorem pad_rank_bound (he : ∀ v w, ⟪e v,w⟫ = ⟪v,p w⟫)
    (hp : ‖p‖ ≤ 1) (A : E →L[ℝ] E) (f g : E) {n : ℕ} (hn : 0 < n) :
    ‖(pad e p A)^n - (innerSL ℝ (e g)).smulRight (e f)‖ ≤
      ‖A^n - (innerSL ℝ g).smulRight f‖ := by
  let B := A^n - (innerSL ℝ g).smulRight f
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  have heq : ((pad e p A)^n - (innerSL ℝ (e g)).smulRight (e f)) w = e (B (p w)) := by
    change ((pad e p A)^n) w - ⟪e g,w⟫ • e f =
      e ((A^n) (p w) - ⟪g,p w⟫ • f)
    rw [pad_pow_apply he _ hn,he,map_sub,map_smul]
  rw [heq,e.norm_map]
  refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (p.le_opNorm w).trans ((mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (one_mul _))

#print axioms pad_rank_bound
end
end KiwiLean.P4a.Perron
