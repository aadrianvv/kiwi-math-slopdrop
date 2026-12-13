import KiwiLean.P6c.InternalLoss
import KiwiLean.P6c.MixedOrientation

/-! A common quantitative bound for mixed orientations and internal edges. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

private theorem internal_weakening {n r t h p w : ℕ} (hn : 0 < n) (he : n = r+t)
    (hcmp : 2*p + r.factorial*t.factorial ≤ 2*w) :
    (p:ℝ)/n.factorial + (h:ℝ)/(2*(4*(n:ℝ)+h))/(4*(n:ℝ))^r ≤ (w:ℝ)/n.factorial := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hden : n.factorial ≤ r.factorial*t.factorial * (4*n)^r := by
    calc
      _ = t.factorial * n.descFactorial r := by
        have h₀ := Nat.factorial_mul_descFactorial (show r ≤ n by omega)
        rw [show n-r = t by omega] at h₀
        exact h₀.symm
      _ ≤ _ := Nat.mul_le_mul
        (by
          have hr : 1 ≤ r.factorial := Nat.factorial_pos r
          simpa only [one_mul] using Nat.mul_le_mul_right t.factorial hr)
        ((Nat.descFactorial_le_pow n r).trans (Nat.pow_le_pow_left (by omega) r))
  have hden' : (n.factorial:ℝ) ≤ (r.factorial:ℝ)*t.factorial * (4*(n:ℝ))^r := by
    exact_mod_cast hden
  have hc : (h:ℝ)/(2*(4*(n:ℝ)+h)) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hw : 2*(p:ℝ) + (r.factorial:ℝ)*t.factorial ≤ 2*(w:ℝ) := by exact_mod_cast hcmp
  calc
    _ ≤ (p:ℝ)/n.factorial + (1/2)/(4*(n:ℝ))^r :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hc (by positivity))
    _ ≤ _ := by
      rw [add_comm,← le_sub_iff_add_le,← sub_div]
      apply (div_le_div_iff₀ (by positivity) hf).mpr
      have hprod := mul_le_mul_of_nonneg_right hw (show (0:ℝ) ≤ (4*(n:ℝ))^r by positivity)
      linarith only [hden',hprod]

variable {A B V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype V] [DecidableEq V] [PartialOrder V]

/-- Every mixed orientation or internal comparison incurs the same explicit
loss. Here H is any set of leaves common to every center. -/
theorem orientation_loss (e : (A ⊕ B) ≃ V) (N : B → Finset A) (D : Finset A)
    (hL : ∀ b, ∀ a ∈ N b, a ∈ D → e (.inl a) ≤ e (.inr b))
    (hU : ∀ b, ∀ a ∈ N b, a ∉ D → e (.inr b) ≤ e (.inl a))
    (H : Finset B) (hH : ∀ b ∈ H, ∀ a, a ∈ N b)
    (hbad : (D.Nonempty ∧ ∃ a, a ∉ D) ∨ (∃ x y, e (.inl x) < e (.inl y)) ∨
      (∃ x y, e (.inr x) < e (.inr y)))
    (hn : 0 < Fintype.card V) :
    let n := Fintype.card V
    (KiwiLean.P6a.extensions V:ℝ)/n.factorial +
      (H.card:ℝ)/(2*(4*(n:ℝ)+H.card)) / (4*(n:ℝ))^Fintype.card A ≤
      (layerExtensionCount N:ℝ)/n.factorial := by
  by_cases hm : D.Nonempty ∧ ∃ a, a ∉ D
  · obtain ⟨⟨x,hx⟩,y,hy⟩ := hm
    exact mixed_orientation_loss e N D hL hU H (fun b hb ↦
      ⟨⟨x,mem_inter.mpr ⟨hH b hb x,hx⟩⟩,⟨y,mem_sdiff.mpr ⟨hH b hb y,hy⟩⟩⟩) hn
  · have hs : (∀ b, ∀ a ∈ N b, e (.inl a) ≤ e (.inr b)) ∨
        (∀ b, ∀ a ∈ N b, e (.inr b) ≤ e (.inl a)) := by
      by_cases hd : D.Nonempty
      · exact Or.inl (fun b a ha ↦ hL b a ha (by
          by_contra hb
          exact hm ⟨hd,a,hb⟩))
      · exact Or.inr (fun b a ha ↦ hU b a ha (fun h ↦ hd ⟨a,h⟩))
    exact internal_weakening hn ((Fintype.card_congr e).symm.trans Fintype.card_sum)
      (same_orientation_internal_loss e N hs (hbad.resolve_left hm))

#print axioms orientation_loss
end
end KiwiLean.P6c
