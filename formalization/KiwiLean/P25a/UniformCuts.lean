import KiwiLean.P25a.SharedPatch

/-! R407, PATCHES §4. Uniform finite arity of cut witnesses. The two
limit subrows have disjoint index sets, with one on both sides of the
other. This makes them mutually indiscernible. Shared frames would
force a point to break both, contradicting exclusion. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I Y : ℚ ↪ α} {n : ℕ}

theorem LimitPair.impossible (h : LimitPair G I Y) (laws : SequenceLaws G)
    (order : ∀ I, Carrier G I → Test G I n) : False := by
  classical
  let l := (Order.iso_of_countable_dense ℚ (Set.Iio (0 : ℚ))).some
  let u := (Order.iso_of_countable_dense ℚ (Set.Ioi (1 : ℚ))).some
  let : Nonempty (Set.Ioo (0 : ℚ) 1) := by
    obtain ⟨z,hz,hz'⟩ := exists_between (show (0 : ℚ) < 1 by decide)
    exact ⟨⟨z,hz,hz'⟩⟩
  let c := (Order.iso_of_countable_dense ℚ (Set.Ioo (0 : ℚ) 1)).some
  let f (z : ℚ) := if z < 0 then (l z).val else (u z).val
  have sm : StrictMono f := by
    intro a b ab
    by_cases bh : b < 0
    · simp only [f,bh,ab.trans bh,↓reduceIte]
      exact l.strictMono ab
    by_cases ah : a < 0
    · simp only [f,bh,ah,↓reduceIte]
      exact lt_trans (l a).property (lt_trans (by decide : (0 : ℚ) < 1) (u b).property)
    simp only [f,bh,ah,↓reduceIte]
    exact u.strictMono ab
  let r : ℚ ↪o ℚ := OrderEmbedding.ofStrictMono f sm
  let s : ℚ ↪o ℚ := c.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have low {x : ℚ} (hx : x < 0) (t : ℚ) : r x < s t := by
    change f x < s t
    simp only [f,hx,↓reduceIte]
    exact lt_trans (l x).property (c t).property.1
  have high {x : ℚ} (hx : 0 ≤ x) (t : ℚ) : s t < r x := by
    change s t < f x
    simp only [f,hx.not_gt,↓reduceIte]
    exact lt_trans (c t).property.2 (u x).property
  have diff (x t : ℚ) : r x ≠ s t := (lt_or_ge x 0).elim
    (fun hx => (low hx t).ne) (fun hx => (high hx t).ne.symm)
  obtain ⟨P,hP,cP⟩ := (Set.Iio_infinite (0 : ℚ)).exists_subset_card_eq (n+4)
  obtain ⟨Q,hQ,cQ⟩ := (Set.Ioi_infinite (1 : ℚ)).exists_subset_card_eq (n+4)
  let p := P.orderEmbOfFin cP
  let q := Q.orderEmbOfFin cQ
  have lp (i) : p i < 0 := hP (P.orderEmbOfFin_mem cP i)
  have hq (i) : 1 < q i := hQ (Q.orderEmbOfFin_mem cQ i)
  obtain ⟨y,iy,yy⟩ := h.common laws order r s p q (s 0) (s 1)
    (s.strictMono (by decide)) (fun i => low (lp i) _)
    (fun i => s.strictMono (lp i))
    (fun i => high (le_trans (by decide : (0 : ℚ) ≤ 1) (hq i).le) _)
    (fun i => s.strictMono (hq i))
  have over : Over G (r.toEmbedding.trans I) (s.toEmbedding.trans Y) := by
    intro a k v w _ _
    exact h.quiet (s a) k (v.trans r) (w.trans r) (fun _ => diff _ _) (fun _ => diff _ _)
  have back : Over G (s.toEmbedding.trans Y) (r.toEmbedding.trans I) := by
    apply laws.opposite (h.left.subrow r) over 0
    intro k v w _ _
    exact h.paired.swap.before (r 0) k (v.trans s) (w.trans s)
      (fun _ => high le_rfl _) (fun _ => high le_rfl _)
  have ok := laws.exclude (h.left.subrow r) (h.right.subrow s) over back (y := y)
    (fun good => iy ∅ (good.mono (Set.subset_univ _)))
  exact yy ∅ (ok.mono (Set.subset_univ _))

theorem uniform_cuts [Infinite α] (rows : RowLaws G) (seq : SequenceLaws G)
    (o : ∀ n, Finite (TupleOrbits G α n)) : ∃ k, ShortCuts G k := by
  by_contra! no
  obtain ⟨n,test⟩ := rows.uniform_order o
  obtain ⟨I,Y,h⟩ := limit_pair rows o no
  exact h.impossible seq test

#print axioms uniform_cuts
end KiwiLean.P25a
