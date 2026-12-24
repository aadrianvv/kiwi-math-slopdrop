import KiwiLean.R418.UnlabelledFrame
import KiwiLean.R418.ShufflePositions
import Mathlib.Data.Fintype.Sum

/-! R418 §4, equation (2) for the actual finite tuple orbit space. Build
its large ordered tuples from single-gap placements; no simultaneous
realization, orbit-count inequality or globally compatible lifts are assumed. -/
namespace KiwiLean.R418

open Finset
open scoped Pointwise

variable {α G : Type*} [Group G] [MulAction G α]

/-- The order and cut tests on a chosen anchored list plus independently
relocated, individually distinguished tuple representatives in each gap. -/
structure TupleShuffleFrame (G α : Type*) [Group G] [MulAction G α] (n b k t : ℕ) where
  pads : Fin b ↪ α
  testArity : ℕ
  testPads : Fin testArity ↪ α
  testIn : ∀ a, ∃ d, pads d = testPads a
  marker : Fin (k+1) ↪ α
  disjoint : ∀ p j, pads p ≠ marker j
  orderTest : ∀ (g : G), (∀ a, g • testPads a = testPads a) → ∀ i j i' j',
     g • marker i = marker i' → g • marker j = marker j' → i < j → i' < j'
  piece : Fin k → Fin t → Fin n ↪ α
  offPads : ∀ i a j p, piece i a j ≠ pads p
  offMarkers : ∀ i a j p, piece i a j ≠ marker p
  uniqueCut : ∀ i a j l, CutChange G testPads marker l (piece i a j) ↔ l = i
  distinguish : ∀ i a c (g : G), (∀ d, g • pads d = pads d) →
     (∀ j, g • piece i a j = piece i c j) → a = c

private abbrev Positions (b k n : ℕ) := Fin b ⊕ Fin (k+1) ⊕ (Fin k × Fin n)
private abbrev ShuffleCode (k n t : ℕ) := Equiv.Perm (Fin (k+1)) × BlockShape k n × (Fin k → Fin t)

/-- The finite labelled count with factorial costs cleared. Marker positions
are freely permuted; the `(n!)^k` on the right charges exactly for forgetting
the internal position-order in each of the `k` data blocks. -/
theorem tuple_shuffle_count {n b k t : ℕ} (F : TupleShuffleFrame G α n b k t)
    [Finite (TupleOrbits G α (b+(k+1)+k*n))] :
    (k+1).factorial * (k*n).factorial * t^k ≤
      Nat.card (TupleOrbits G α (b+(k+1)+k*n)) * n.factorial^k := by
  classical
  let N := b+(k+1)+k*n
  let ν : Fin N ≃ Positions b k n := Fintype.equivOfCardEq (by simp [Positions,N]; omega)
  let data (w : Fin k → Fin t) (z : Fin k × Fin n) := F.piece z.1 (w z.1) z.2
  have dataInj (w) : Function.Injective (data w) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ H
    have cut := (F.uniqueCut i (w i) j i).mpr rfl
    change CutChange G F.testPads F.marker i (data w (i,j)) at cut
    rw [H] at cut
    have hi := (F.uniqueCut i' (w i') j' i).mp cut
    subst i'; exact Prod.ext rfl ((F.piece i (w i)).injective H)
  let value (c : ShuffleCode k n t) : Positions b k n → α :=
    Sum.elim F.pads (Sum.elim (fun i => F.marker (c.1 i))
      (fun z => data c.2.2 (c.2.1.orient z)))
  have vinj (c) : Function.Injective (value c) := by
    apply F.pads.injective.sumElim
    · apply (F.marker.injective.comp c.1.injective).sumElim
      · exact (dataInj c.2.2).comp c.2.1.orient.injective
      · intro i z; exact (F.offMarkers _ _ _ _).symm
    · intro p z; cases z with
      | inl i => exact F.disjoint p (c.1 i)
      | inr j => exact (F.offPads _ _ _ p).symm
  let placed (c : ShuffleCode k n t) : Fin N ↪ α := ⟨fun z => value c (ν z),(vinj c).comp ν.injective⟩
  let orb (c : ShuffleCode k n t) : TupleOrbits G α N := Quotient.mk _ (placed c)
  have inject : Function.Injective orb := by
    rintro ⟨r,p,w⟩ ⟨s,q,v⟩ he
    -- `orbitRel` relates x,y by a witness sending y to x.
    obtain ⟨g,hg⟩ := Quotient.exact he
    have move (z : Positions b k n) : g • value (s,q,v) z = value (r,p,w) z := by
      have H := DFunLike.congr_fun hg (ν.symm z)
      change g • value (s,q,v) (ν (ν.symm z)) = value (r,p,w) (ν (ν.symm z)) at H
      simpa only [Equiv.apply_symm_apply] using H
    have hp (i) : g • F.pads i = F.pads i := move (Sum.inl i)
    have ht (i) : g • F.testPads i = F.testPads i := by
      obtain ⟨j,hj⟩ := F.testIn i; rw [← hj]; exact hp j
    have hm (i) : g • F.marker (s i) = F.marker (r i) := move (Sum.inr (Sum.inl i))
    let π : Equiv.Perm (Fin (k+1)) := s.symm.trans r
    have hπ (i) : g • F.marker i = F.marker (π i) := by
      simpa only [Equiv.apply_symm_apply,π,Equiv.trans_apply] using hm (s.symm i)
    have hprec : StrictMono π := fun i j hij => F.orderTest g ht i j _ _ (hπ i) (hπ j) hij
    have hmark (i) : g • F.marker i = F.marker i := by simpa only [hprec.eq_id,id_eq] using hπ i
    have hrs : r = s := Equiv.ext (fun i => F.marker.injective ((hm i).symm.trans (hmark (s i))))
    subst s
    have hdata (z : Fin k × Fin n) : g • data v (q.orient z) = data w (p.orient z) :=
      move (Sum.inr (Sum.inr z))
    have hq : q = p := by
      apply Subtype.ext; funext z
      let a := q.orient z
      let a' := p.orient z
      have h := cutChange_smul F.testPads F.marker a.1 g ht hmark
        ((F.uniqueCut a.1 (v a.1) a.2 a.1).mpr rfl)
      change CutChange G F.testPads F.marker a.1 (g • data v (q.orient z)) at h
      rw [hdata] at h
      exact (q.orient_fst z).symm.trans (((F.uniqueCut a'.1 (w a'.1) a'.2 a.1).mp h).trans (p.orient_fst z))
    subst q
    have hv : v = w := by
      funext i; apply F.distinguish i _ _ g hp; intro j
      have H := hdata (p.orient.symm (i,j))
      simpa only [Equiv.apply_symm_apply] using H
    rw [hv]
  have HC := Nat.card_le_card_of_injective orb inject
  have shapeCount : Nat.card (ShuffleCode k n t) =
      (k+1).factorial * (Nat.card (BlockShape k n) * t^k) := by
    simp only [ShuffleCode,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := Equiv.Perm (Fin (k+1))),Fintype.card_perm,Fintype.card_fin]
  rw [shapeCount] at HC
  calc (k+1).factorial * (k*n).factorial * t^k =
        ((k+1).factorial * (Nat.card (BlockShape k n) * t^k)) * n.factorial^k := by
         rw [← BlockShape.card_mul_factorials k n]; ring
       _ ≤ _ := Nat.mul_le_mul_right _ HC

end KiwiLean.R418
