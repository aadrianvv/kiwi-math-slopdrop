module
public import KiwiLean.P3aRepresentations
public import KiwiLean.P3aPlainCover
public import KiwiLean.P3aExcess
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! The positive-weight constructive direction for an arbitrary indexing of the list. -/
@[expose] public section
namespace KiwiLean.P3a
open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def reindexRep (e : ι ≃ κ) (w : κ → ℕ) (A : Set ℕ) (n : ℕ) :
    Rep (fun i => w (e i)) A n ≃ Rep w A n where
  toFun x := ⟨fun j => x.val (e.symm j), fun j => x.property.1 _, by
    apply Eq.trans _ x.property.2
    simpa only [Equiv.apply_symm_apply] using (e.symm.sum_comp fun i => w (e i) * x.val i)⟩
  invFun y := ⟨fun i => y.val (e i), fun _ => y.property.1 _, by
    exact (e.sum_comp fun j => w j * y.val j).trans y.property.2⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.val (e.symm_apply_apply i))
  right_inv y := Subtype.ext (funext fun j => congrArg y.val (e.apply_symm_apply j))

/-- The existence property in Sárközy–Sós Problem 7.1 for an indexed list. -/
def Achieves (w : ι → ℕ) (c : ℕ) : Prop :=
  ∃ A : Set ℕ, A.Infinite ∧ (∀ x ∈ A, 0 < x) ∧ ∃ N, ∀ n ≥ N, repCount w A n = c

theorem achieves_of_normalized {c N : ℕ} {w : ι → ℕ} {A : Set ℕ}
    (hc : 0 < c) (h : ∀ n ≥ N, repCount w A n = c) : Achieves w c := by
  obtain ⟨B,hpos,hB⟩ := exists_positive_shift h
  exact ⟨B,infinite_of_eventual_positive hc hB,hpos,_,hB⟩

theorem achieves_reindex (e : ι ≃ κ) {w : κ → ℕ} {c : ℕ} (h : Achieves w c) :
    Achieves (fun i => w (e i)) c := by
  obtain ⟨A,hi,hp,N,hr⟩ := h
  refine ⟨A,hi,hp,N,fun n hn => ?_⟩
  exact (Nat.card_congr (reindexRep e w A n)).trans (hr n hn)

/-- Every finite-excess cover realizes the power of the base indexed by its total excess. -/
theorem achieves_of_cover_excess {b k : ℕ} (hb : 1 < b) {B : Finset ℕ}
    (hk : IsCoverExcess B k) : Achieves (fun i : B => b^i.val) (b^k) := by
  classical
  obtain ⟨T,N,hcov,huni,he⟩ := hk
  let C := digitCoverWithCutoff N hcov huni
  have hcard : Fintype.card (ExtraSlot C) = k := (card_extraSlot_eq_excess C).trans (by
    rw [he, show C.cutoff = N from digitCoverWithCutoff_cutoff N hcov huni])
  apply achieves_of_normalized (A := digitSet b T) (N := extraOnset (extraCost (b := b) C)) (pow_pos (by omega) _)
  intro n hn
  simpa [Fintype.card_fun, hcard] using repCount_factorized_eventually
    (digitSplit C hb) (extraCost C) (digitSplit_value C hb) hn

/-- Constructive direction of the arbitrary-length positive-weight criterion.
The equivalence records the distinct exponents of the original indexed weights. -/
theorem positive_weights_sufficiency {b : ℕ} (hb : 1 < b) {B : Finset ℕ} (hz : 0 ∈ B)
    (ht : TilesFiniteCyclic B) (e : ι ≃ B) (w : ι → ℕ) (hw : ∀ i, w i = b^(e i).val) :
    ∃ c > 0, Achieves w c := by
  classical
  obtain ⟨T,hcov,N,huni⟩ := exists_finiteExcessCover_of_tilesFiniteCyclic hz ht
  let k := ∑ j ∈ range N, (Nat.card (NatCoverRep B T j) - 1)
  have h := achieves_of_cover_excess hb (show IsCoverExcess B k from ⟨T,N,hcov,huni,rfl⟩)
  exact ⟨b^k, pow_pos (by omega) _, (funext hw) ▸ achieves_reindex e h⟩

#print axioms positive_weights_sufficiency
#print axioms achieves_of_cover_excess
end KiwiLean.P3a
