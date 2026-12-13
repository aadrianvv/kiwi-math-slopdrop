module

public import KiwiLean.P6a.Poset

/-! Stanley's transfer map on integral points of the order and chain polytopes.
At a vertex, the order label is its chain weight plus the maximum label
of a strict predecessor, with the empty maximum interpreted as zero. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
open scoped Classical
noncomputable section

namespace Stanley

variable {V : Type} [Fintype V] [PartialOrder V] {k : ℕ}

def below (i : V) := univ.filter (fun j => j < i)

lemma mem_below {i j : V} : j ∈ below i ↔ j < i := by simp [below]

/-- Subtract the largest label of a strict predecessor. -/
def transfer (f : V → ℕ) (i : V) := f i - (below i).sup f

/-- Longest chain weight with top vertex i. -/
def height (z : V → ℕ) : V → ℕ :=
  wellFounded_lt.fix (C := fun _ : V => ℕ) fun i rec =>
    z i + (below i).attach.sup (fun j => rec j.val (mem_below.mp j.property))

lemma height_eq (z : V → ℕ) (i : V) :
    height z i = z i + (below i).sup (height z) := by
  unfold height
  rw [WellFounded.fix_eq]
  exact congrArg (z i + ·) (sup_attach _ _)

lemma height_mono (z : V → ℕ) : Monotone (height z) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with h | rfl
  · rw [height_eq z j]
    exact (Finset.le_sup (mem_below.mpr h)).trans (Nat.le_add_left _ _)
  · exact le_rfl

/-- The recurrence is realized by a chain of comparable vertices. -/
lemma height_chain [DecidableEq V] (z : V → ℕ) (i : V) :
    ∃ S : Finset V, (compGraph V).IsClique (S : Set V) ∧ (∀ j ∈ S, j ≤ i) ∧
      ∑ j ∈ S, z j = height z i := by
  induction i using (wellFounded_lt (α := V)).induction with
  | h i ih =>
    rw [height_eq]
    rcases (below i).eq_empty_or_nonempty with h | h
    · exact ⟨{i}, by simp, by simp, by simp [h]⟩
    obtain ⟨j,hj,hmax⟩ := exists_mem_eq_sup _ h (height z)
    have hji := mem_below.mp hj
    obtain ⟨S,hc,hle,he⟩ := ih j hji
    have hlt (x) (hx : x ∈ S) : x < i := (hle x hx).trans_lt hji
    refine ⟨insert i S, ?_, ?_, ?_⟩
    · rw [coe_insert]
      exact hc.insert (fun x hx _ => compGraph_adj.mpr (Or.inr (hlt x hx)))
    · rw [forall_mem_insert]
      exact ⟨le_rfl,fun x hx => (hlt x hx).le⟩
    · rw [sum_insert (fun hx => (hlt i hx).false), he, hmax]

lemma height_mem [DecidableEq V] {z : V → ℕ} (hz : z ∈ grid (compGraph V) k) : height z ∈ orders V k := by
  refine mem_orders.mpr ⟨height_mono z, fun i => ?_⟩
  obtain ⟨S,hc,_,he⟩ := height_chain z i
  exact he.symm.trans_le (mem_grid.mp hz S hc)

lemma transfer_height (z : V → ℕ) : transfer (height z) = z := by
  funext i
  rw [transfer, height_eq z i, Nat.add_sub_cancel]

lemma height_transfer {f : V → ℕ} (hf : Monotone f) : height (transfer f) = f := by
  funext i
  induction i using (wellFounded_lt (α := V)).induction with
  | h i ih =>
    have he : (below i).sup (height (transfer f)) = (below i).sup f :=
      sup_congr rfl fun j hj => ih j (mem_below.mp hj)
    rw [height_eq, he, transfer, Nat.sub_add_cancel]
    exact Finset.sup_le fun j hj => hf (mem_below.mp hj).le

/-- Along a chain the transferred labels telescope to at most the last label.
Comparability turns any maximal member into a greatest member. -/
lemma transfer_sum [DecidableEq V] {f : V → ℕ} (hf : Monotone f) (S : Finset V)
    (hc : (compGraph V).IsClique (S : Set V)) : ∑ i ∈ S, transfer f i ≤ S.sup f := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp
    obtain ⟨i,hi,hmax⟩ := exists_maximal hn
    have sub : S.erase i ⊆ below i := by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      rcases compGraph_adj.mp (hc hj hi hne) with h | h
      · exact mem_below.mpr h
      · exact (h.not_ge (hmax hj h.le)).elim
    have hc' : (compGraph V).IsClique ((S.erase i : Finset V) : Set V) :=
      SimpleGraph.IsClique.subset (coe_subset.mpr (erase_subset i S)) hc
    have hsum := (ih _ (erase_ssubset hi) hc').trans (sup_mono sub)
    have hle : (below i).sup f ≤ f i := Finset.sup_le fun j hj => hf (mem_below.mp hj).le
    rw [← sum_erase_add _ _ hi]
    apply le_trans _ (Finset.le_sup hi)
    exact (Nat.add_le_add_right hsum _).trans_eq (Nat.add_sub_of_le hle)

lemma transfer_mem [DecidableEq V] {f : V → ℕ} (hf : f ∈ orders V k) :
    transfer f ∈ grid (compGraph V) k := by
  obtain ⟨hm,hk⟩ := mem_orders.mp hf
  exact mem_grid.mpr fun S hc => (transfer_sum hm S hc).trans (Finset.sup_le fun i _ => hk i)

end Stanley

open Stanley in
/-- Stanley's bijection at every integral dilation, including zero. -/
theorem grid_orders (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] (k : ℕ) :
    (grid (compGraph V) k).card = (orders V k).card :=
  card_nbij' height transfer (fun _ hz => height_mem hz) (fun _ hf => transfer_mem hf)
    (fun z _ => transfer_height z) (fun _ hf => height_transfer (mem_orders.mp hf).1)

end
end KiwiLean.P6a
