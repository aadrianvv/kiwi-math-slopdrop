module

public import KiwiLean.R052.Order

@[expose] public section

open Finset
namespace KiwiLean.R052

variable {α : Type*} [DecidableEq α] {P : Finset α} {q : ℕ} (H : Hull P q)
  {f : α → ℕ} {U L X Z R : Finset α}

/-- Take the first point of the generating set past all separators strictly below
the target. Stability then moves the other generators into the two outer blocks. -/
theorem localize (ord : OrderedHull H f) (stable : Stable H f U) (up : U ⊆ P)
    (sub : L ∪ X ∪ Z ∪ R ⊆ U) (lc : L.card = q) (rc : R.card = q)
    (left : Before f L (X ∪ Z)) (right : Before f (X ∪ Z) R) (dis : Disjoint X Z)
    (space : ∀ x ∈ X, ∀ y ∈ X, f x < f y → ∃ z ∈ Z, f x < f z ∧ f z < f y) :
    ∀ T ⊆ X, T.card ≤ q → ∀ y ∈ H.cl T, ∃ x ∈ T, y ∈ H.cl (insert x (L ∪ R)) := by
  classical
  intro T tx tc y hy
  simp only [union_subset_iff] at sub
  obtain ⟨⟨⟨lu,xu⟩,zu⟩,ru⟩ := sub
  have tu := tx.trans xu
  have tp := tu.trans up
  obtain ⟨_,_,b,hb,_,yb⟩ := ord.between T tp y hy
  let S := T.filter fun t => ∀ z ∈ Z, f z < f y → f z < f t
  have bs : b ∈ S := mem_filter.mpr ⟨hb,fun _ _ h => h.trans_le yb⟩
  obtain ⟨x,hx,first⟩ := S.exists_min_image f ⟨b,bs⟩
  obtain ⟨hx,cut⟩ := mem_filter.mp hx
  refine ⟨x,hx,?_⟩
  let A := T.filter fun t => f t < f x
  let B := T.filter fun t => f x < f t
  have at' : A ⊆ T := filter_subset ..
  have bt : B ⊆ T := filter_subset ..
  have split : A ∪ insert x B = T := by
    refine Subset.antisymm (union_subset at' (insert_subset hx bt)) ?_
    intro t ht
    rcases lt_trichotomy (f t) (f x) with h|h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,h⟩)
    · exact mem_union_right _ (mem_insert.mpr (.inl (ord.inj (tp ht) (tp hx) h)))
    · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨ht,h⟩))
  have ac := (card_le_card at').trans tc
  have bc := (card_le_card bt).trans tc
  obtain ⟨A',al,ae⟩ := exists_subset_card_eq (ac.trans lc.ge)
  obtain ⟨B',br,be⟩ := exists_subset_card_eq (bc.trans rc.ge)
  have step : y ∈ H.cl (A' ∪ insert x B) := by
    by_cases ne : A.Nonempty
    · obtain ⟨a,ha,top⟩ := A.exists_max_image f ne
      have fail : ¬ ∀ z ∈ Z, f z < f y → f z < f a := fun h =>
        (mem_filter.mp ha).2.not_ge (first a (mem_filter.mpr ⟨at' ha,h⟩))
      push Not at fail
      obtain ⟨z,hz,zy,az⟩ := fail
      have az' := lt_of_le_of_ne az (fun e => disjoint_left.mp dis (tx (at' ha))
        ((ord.inj (tp (at' ha)) (up (zu hz)) e).symm ▸ hz))
      have zx := cut z hz zy
      have ft := insert_subset hx bt
      refine (stable.left A' A z (insert x B) ?_ ?_ ?_ ?_ ae (ae.le.trans ac)
        ((card_le_card ft).trans tc) y zy.le).mpr (by rw [split]; exact hy)
      · exact union_subset (union_subset (union_subset (al.trans lu) (at'.trans tu))
          (singleton_subset_iff.mpr (zu hz))) (ft.trans tu)
      · exact fun _ hl _ ht => left _ (al hl) _ (mem_union_left _ (tx (at' ht)))
      · intro t ht w hw
        rw [mem_singleton.mp hw]
        rcases mem_union.mp ht with h|h
        · exact left t (al h) z (mem_union_right _ hz)
        · exact (top t h).trans_lt az'
      · intro w hw t ht
        rw [mem_singleton.mp hw]
        rcases mem_insert.mp ht with rfl|h
        · exact zx
        · exact zx.trans (mem_filter.mp h).2
    · have eq := not_nonempty_iff_eq_empty.mp ne
      have eq' := card_eq_zero.mp (ae.trans (by rw [eq,card_empty]))
      rw [eq',← eq,split]
      exact hy
  rw [union_insert,union_comm A' B,← union_insert] at step
  have last : y ∈ H.cl (B' ∪ insert x A') := by
    by_cases ne : B.Nonempty
    · obtain ⟨b,hb,low⟩ := B.exists_min_image f ne
      obtain ⟨z,hz,xz,zb⟩ := space x (tx hx) b (tx (bt hb)) (mem_filter.mp hb).2
      have yz : f y ≤ f z := le_of_not_gt fun h => xz.not_ge (cut z hz h).le
      have fu := insert_subset (tu hx) (al.trans lu)
      have fc : (insert x A').card ≤ q := by
        apply (card_insert_le x A').trans
        rw [ae,← card_insert_of_notMem (show x ∉ A from fun h =>
          (lt_irrefl _ (mem_filter.mp h).2))]
        exact (card_le_card (insert_subset hx at')).trans tc
      refine (stable.right B' B z (insert x A') ?_ ?_ ?_ ?_ be (be.le.trans bc)
        fc y yz).mpr step
      · exact union_subset (union_subset (union_subset (br.trans ru) (bt.trans tu))
          (singleton_subset_iff.mpr (zu hz))) fu
      · exact fun _ ht _ hr => right _ (mem_union_left _ (tx (bt ht))) _ (br hr)
      · intro w hw t ht
        rw [mem_singleton.mp hw]
        rcases mem_union.mp ht with h|h
        · exact right z (mem_union_right _ hz) t (br h)
        · exact zb.trans_le (low t h)
      · intro t ht w hw
        rw [mem_singleton.mp hw]
        rcases mem_insert.mp ht with rfl|h
        · exact xz
        · exact left t (al h) z (mem_union_right _ hz)
    · have eq := not_nonempty_iff_eq_empty.mp ne
      have eq' := card_eq_zero.mp (be.trans (by rw [eq,card_empty]))
      rw [eq',← eq]
      exact step
  rw [union_insert,union_comm B' A'] at last
  exact H.mono (insert_subset_insert x (union_subset_union al br)) last

end KiwiLean.R052
