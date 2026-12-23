import KiwiLean.S0047.ProtectedStripCapacity
import KiwiLean.S0047.SignedTwoBandCut
import KiwiLean.S0047.SignedHorizontalCut
/-! Genuine shape choices for signed cyclic induction. -/
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl

lemma shave_rowLen (μ : YoungDiagram) (q i : ℕ) : (shaveRows μ q).rowLen i=μ.rowLen (i+q) := by
  have E (j) : j<(shaveRows μ q).rowLen i ↔ j<μ.rowLen (i+q) := by rw [←YoungDiagram.mem_iff_lt_rowLen,shave_mem,YoungDiagram.mem_iff_lt_rowLen]
  have := E ((shaveRows μ q).rowLen i); have := E (μ.rowLen (i+q)); omega

lemma shave_card_prefix (μ : YoungDiagram) (q : ℕ) : (shaveRows μ q).card+rowPrefix μ q=μ.card := by
  have one (ν : YoungDiagram) : (shaveRows ν 1).card+ν.rowLen 0=ν.card := by
    have E : shaveRows ν 1=stripRemove ν (ν.rowLen 0) := by
      apply SetLike.ext; rintro ⟨i,j⟩; rw [YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_rowLen,shave_rowLen,stripRemove_full]
    rw [E]; simpa only [min_self] using stripRemove_card ν (ν.rowLen 0)
  induction q with
  | zero => simp [rowPrefix]
  | succ q ih =>
    have he := one (shaveRows μ q)
    rw [shave_rowLen,zero_add,shave_shave,show 1+q=q+1 by omega] at he
    rw [rowPrefix_succ]; omega

lemma choose_reserve_prefix (q k : ℕ) {μ δ : YoungDiagram} (hδ : δ≤μ) (hk : k≤μ.card)
    (hp : μ.card-k+δ.card ≤ rowPrefix μ q) :
    ∃ (ν : YoungDiagram) (bs : List ℕ),δ≤ν ∧ ν.card=k ∧ bs.length=q ∧ SizedStripChain bs ν μ := by
  have E := shave_card_prefix μ q
  have H : (δ⊔shaveRows μ q).card≤δ.card+(shaveRows μ q).card := Finset.card_union_le _ _
  exact choose_reserved_strip_chain q k hδ hk (by omega)

theorem protected_two_band (h : ℕ) (hh : 1≤h) {μ δ : YoungDiagram} (t : Tableau (staircase (h+2)).card μ)
    (hδ : δ≤μ) (hp : 2*h+3+δ.card≤rowPrefix μ 4)
    (ih : ∀ (ν : YoungDiagram), δ≤ν → ∀ r : Tableau (staircase h).card ν, ∀ p : Bool, HasSignedCyclic r p) :
    ∀ p : Bool, HasSignedCyclic t p := by
  have hm : μ.card=(staircase (h+2)).card := by simpa using (Fintype.card_congr t).symm
  have hc : μ.card=(staircase h).card+(2*h+3) := by rw [hm,staircase_card_succ,staircase_card_succ]; omega
  obtain ⟨ν,bs,hn,hN,hB,H⟩ := choose_reserve_prefix 4 (staircase h).card hδ (by omega) (by omega)
  let r := canonicalTableau ν hN
  exact double_two_band_cut h hh t r H hB.le (ih ν hn r)

#print axioms protected_two_band
end
end KiwiLean.S0047.Cut
