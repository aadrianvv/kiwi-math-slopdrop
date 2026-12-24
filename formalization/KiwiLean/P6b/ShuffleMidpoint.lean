import Mathlib

/-! Any interleaving with enough letters of both chains on both sides
of a cut obeys every sparse cross-comparison. -/
namespace KiwiLean.P6b.TwoPart
open Finset
noncomputable section

open Classical in
theorem midpoint_cross {m j : ℕ} (R : Fin m → Fin j → Prop)
    (hmon : ∀ {a a' b b'}, a' ≤ a → b ≤ b' → R a b → R a' b')
    {Δ : ℕ}
    (hleft : ∀ b, (univ.filter (fun a ↦ R a b)).card ≤ Δ)
    (hright : ∀ a, (univ.filter (fun b ↦ R a b)).card ≤ Δ)
    {L : Fin m → ℕ} {S : Fin j → ℕ}
    (hL : StrictMono L) (hS : StrictMono S) (mid : ℕ)
    (hl : Δ < (univ.filter (fun a ↦ L a < mid)).card)
    (hr : Δ < (univ.filter (fun b ↦ mid ≤ S b)).card)
    {a : Fin m} {b : Fin j} (hab : R a b) :
    L a < S b := by
  classical
  have hc : a.val+1 ≤ Δ := by
    refine le_trans ?_ (hleft b)
    rw [← Fin.card_Iic a]
    exact card_le_card (fun x hx ↦ mem_filter.mpr ⟨mem_univ _,hmon (mem_Iic.mp hx) le_rfl hab⟩)
  have hd : j-b.val ≤ Δ := by
    refine le_trans ?_ (hright a)
    rw [← Fin.card_Ici b]
    exact card_le_card (fun x hx ↦ mem_filter.mpr ⟨mem_univ _,hmon le_rfl (mem_Ici.mp hx) hab⟩)
  have ha : L a < mid := by
    by_contra! h
    have H : (univ.filter (fun u ↦ L u < mid)).card ≤ a.val := by
      rw [← Fin.card_Iio a]
      apply card_le_card
      intro c hc
      exact mem_Iio.mpr (hL.lt_iff_lt.mp ((mem_filter.mp hc).2.trans_le h))
    omega
  have hb : mid ≤ S b := by
    by_contra! h
    have H : (univ.filter (fun u ↦ mid ≤ S u)).card ≤ j-1-b.val := by
      rw [← Fin.card_Ioi b]
      apply card_le_card
      intro c hc
      exact mem_Ioi.mpr (hS.lt_iff_lt.mp (h.trans_le (mem_filter.mp hc).2))
    have hj := b.isLt
    omega
  exact ha.trans_le hb

#print axioms midpoint_cross
end
end KiwiLean.P6b.TwoPart
