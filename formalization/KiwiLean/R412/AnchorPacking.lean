import KiwiLean.R412.CircularCharge
import KiwiLean.R412.StarCharts

/-!
# R412: packing the expanded anchor list

An expanded net includes points at most fifty anchor indices from a
primary or the added endpoint. In coarse distance that is at most
3200 D. Any separated subset of one such window has at most 201
points. The exceptional two-endpoint path needs no spacing assumption.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Threshold

variable {X J : Type*}

theorem spaced_card (r : J → ℝ) {d a b : ℝ} (hd : 0 < d)
    (hsep : ∀ i j, i ≠ j → d ≤ |r i - r j|) (S : Finset J)
    (hab : a ≤ b) (h : ∀ i ∈ S, a ≤ r i ∧ r i ≤ b) :
    S.card * d ≤ (b - a) + d := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hn
    · simp only [h0,card_empty,Nat.cast_zero,zero_mul]
      linarith
    obtain ⟨i,hi,hu⟩ := S.exists_max_image r hn
    have hc : (S.card:ℝ) = (S.erase i).card + 1 := by exact_mod_cast (card_erase_add_one hi).symm
    rw [hc,add_mul,one_mul]
    have hb := (h i hi).2
    have hl := (h i hi).1
    rcases (S.erase i).eq_empty_or_nonempty with h0|hn'
    · simp only [h0,card_empty,Nat.cast_zero,zero_mul]
      linarith
    have he (j : J) (hj : j ∈ S.erase i) : a ≤ r j ∧ r j ≤ r i - d := by
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have hh := hsep i j hne.symm
      rw [abs_of_nonneg (sub_nonneg.mpr (hu j hj'))] at hh
      exact ⟨(h j hj').1,by linarith⟩
    obtain ⟨j,hj⟩ := hn'
    have hh := ih _ (erase_ssubset hi) ((he j hj).1.trans (he j hj).2) he
    linarith

variable [Fintype J]

/-- Observable signed profiles and their order constraints, together
with the primary expansion property of the selected anchor net. -/
structure AnchorOrder (W : RawNet X J) (D ε : ℝ) where
  ρ : X → ℝ
  site : J → X
  metric : PseudoMetricSpace X
  unit_pos : 0 < D
  scale_pos : 0 < ε
  spacing : Fintype.card J ≤ 2 ∨ ∀ i j, i ≠ j → 32*D ≤ |ρ (site i) - ρ (site j)|
  ordered : ∀ x y z, ρ x + 10*D < ρ y → ρ y + 10*D < ρ z →
    max (pdist metric x y) (pdist metric y z) ≤ pdist metric x z
  signed_left : ∀ i x, ρ x + 10*D < ρ (site i) → W.value i x = -pdist metric (site i) x
  signed_right : ∀ i x, ρ (site i) + 10*D < ρ x → W.value i x = pdist metric (site i) x
  increasing : ∀ i x y, ρ x + 10*D < ρ y → W.value i x ≤ W.value i y
  primary : Finset J
  terminal : J
  separated : ∀ i ∈ primary, ∀ j ∈ primary, i ≠ j → ε ≤ pdist metric (site i) (site j)
  expanded : ∀ j, ∃ i ∈ insert terminal primary, |ρ (site j) - ρ (site i)| ≤ 3200*D

namespace AnchorOrder

variable {W : RawNet X J} {D ε : ℝ} (H : AnchorOrder W D ε)

def pos (j : J) := H.ρ (H.site j)

def window (x : ℝ) : Finset J := univ.filter fun i => |H.pos i - x| ≤ 3200*D

theorem mem_window {x : ℝ} {i : J} : i ∈ H.window x ↔ |H.pos i - x| ≤ 3200*D :=
  mem_filter.trans (and_iff_right (mem_univ i))

theorem window_card (x : ℝ) : (H.window x).card ≤ 201 := by
  rcases H.spacing with h|h
  · exact (card_le_univ _).trans (h.trans (by decide))
  have hd := H.unit_pos
  have he := spaced_card H.pos (d := 32*D) (a := x-3200*D) (b := x+3200*D)
    (by positivity) h (H.window x) (by linarith) fun i hi => by
      obtain ⟨hl,hu⟩ := abs_le.mp ((H.mem_window).mp hi)
      constructor <;> linarith
  have hc : ((H.window x).card:ℝ) ≤ 201 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 32*D by positivity)
    linarith
  exact_mod_cast hc

theorem span_card {Δ a b : ℝ} (S : Finset J) (hd : 1 ≤ Δ) (hab : a ≤ b)
    (hwidth : b-a ≤ 200*Δ*D + 20*D) (hS : ∀ i ∈ S, a ≤ H.pos i ∧ H.pos i ≤ b) :
    (S.card:ℝ) ≤ 8*Δ := by
  rcases H.spacing with h|h
  · have hh : (S.card:ℝ) ≤ 2 := by exact_mod_cast (card_le_univ S).trans h
    linarith
  have hp := H.unit_pos
  have he := spaced_card H.pos (d := 32*D) (by positivity) h S hab hS
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 32*D by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hd hp.le]

end AnchorOrder

end KiwiLean.R412.Threshold
