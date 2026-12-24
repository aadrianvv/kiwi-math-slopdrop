import KiwiLean.P6c.OrientationLoss
import KiwiLean.P6c.DegreeDomination

/-! Scale the orientation loss by n^r, and compare it with the canonical
competitor at the same center degrees. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

variable {A B V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype V] [DecidableEq V] [PartialOrder V]

theorem orientation_loss_scaled (e : (A ⊕ B) ≃ V) (N : B → Finset A) (D : Finset A)
    (hL : ∀ b, ∀ a ∈ N b, a ∈ D → e (.inl a) ≤ e (.inr b))
    (hU : ∀ b, ∀ a ∈ N b, a ∉ D → e (.inr b) ≤ e (.inl a))
    (H : Finset B) (hH : ∀ b ∈ H, ∀ a, a ∈ N b)
    (hbad : (D.Nonempty ∧ ∃ a, a ∉ D) ∨ (∃ x y, e (.inl x) < e (.inl y)) ∨
      (∃ x y, e (.inr x) < e (.inr y)))
    (hn : 0 < Fintype.card V) (γ : ℝ) (hγ : 0 ≤ γ)
    (hγH : γ*(Fintype.card V:ℝ) ≤ H.card) :
    let n := Fintype.card V
    let r := Fintype.card A
    (n:ℝ)^r*((KiwiLean.P6a.extensions V:ℝ)/n.factorial) + γ/(10*(4:ℝ)^r) ≤
      (n:ℝ)^r*((layerExtensionCount
          (canonicalNeighbors (Fintype.card B) (layerDegree N)):ℝ)/n.factorial) := by
  let n := Fintype.card V
  let r := Fintype.card A
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hHn : H.card ≤ n := by
    have H₁ : H.card ≤ Fintype.card B := Finset.card_le_univ _
    have H₂ := Fintype.card_congr e
    rw [Fintype.card_sum] at H₂
    dsimp [n]
    omega
  have hHnR : (H.card:ℝ) ≤ n := by exact_mod_cast hHn
  have hnp : (n:ℝ)^r ≠ 0 := (pow_pos hnR _).ne'
  have hmargin : γ/10 ≤ (H.card:ℝ)/(2*(4*(n:ℝ)+H.card)) := by
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hHnR hγ
    nlinarith only [hh,hγH]
  have hdom := canonical_fixed_degree_domination N
  have hdomR : (layerExtensionCount N:ℝ) ≤
      layerExtensionCount (canonicalNeighbors (Fintype.card B) (layerDegree N)) := by
    exact_mod_cast hdom
  have hden : 0 ≤ (n.factorial:ℝ) := by positivity
  have hor := orientation_loss e N D hL hU H hH hbad hn
  change _ + (H.card:ℝ)/(2*(4*(n:ℝ)+H.card))/(4*(n:ℝ))^r ≤ _ at hor
  have HS := mul_le_mul_of_nonneg_left
    (hor.trans (div_le_div_of_nonneg_right hdomR hden)) (pow_nonneg hnR.le r)
  rw [mul_add] at HS
  have hid (z : ℝ) : (n:ℝ)^r*(z/(4*(n:ℝ))^r) = z/(4:ℝ)^r := by
    rw [mul_pow]
    field_simp [hnp]
  rw [hid] at HS
  have Hm := div_le_div_of_nonneg_right hmargin (show (0:ℝ) ≤ (4:ℝ)^r by positivity)
  have he : γ/10/(4:ℝ)^r = γ/(10*(4:ℝ)^r) := by rw [div_div]
  rw [he] at Hm
  exact (add_le_add le_rfl Hm).trans HS

#print axioms orientation_loss_scaled
end
end KiwiLean.P6c
