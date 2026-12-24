import KiwiLean.P7a.CoreCounting

/-! Counting memberships in rectangles by the rows they cover. -/
namespace KiwiLean.P7a
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y S R : Finset V} {c D T E : ℝ} {k : ℕ}

/-- A triangle on a crossing edge must have its third vertex in the exceptional set. -/
private lemma row_cover (H : Core G X Y S c) (cov : Covered G) {x : V} (hx : x ∈ X) :
    degOn G x Y ≤ ∑ v ∈ G.neighborFinset x ∩ S, degOn G v Y := by
  let U := G.neighborFinset x ∩ S
  let f (v : V) := G.neighborFinset v ∩ Y
  have sub : G.neighborFinset x ∩ Y ⊆ U.biUnion f := by
    intro y hy
    obtain ⟨hxy, hy⟩ := mem_inter.mp hy
    have hc := cov x y ((G.mem_neighborFinset x y).mp hxy)
    unfold codeg at hc
    have hp : 0 < (G.neighborFinset x ∩ G.neighborFinset y).card :=
      Nat.zero_lt_of_lt (by exact_mod_cast hc : 1 ≤ _)
    obtain ⟨v, hv⟩ := card_pos.mp hp
    obtain ⟨hxv, hyv⟩ := mem_inter.mp hv
    have ha := (G.mem_neighborFinset x v).mp hxv
    have hb := (G.mem_neighborFinset y v).mp hyv
    have hs : v ∈ S := by
      have hall : v ∈ X ∪ Y ∪ S := H.all.symm ▸ mem_univ v
      rcases mem_union.mp hall with h | h
      · rcases mem_union.mp h with h | h
        · exact (H.indA x hx v h ha).elim
        · exact (H.indB y hy v h hb).elim
      · exact h
    exact mem_biUnion.mpr ⟨v, mem_inter.mpr ⟨hxv, hs⟩,
      mem_inter.mpr ⟨(G.mem_neighborFinset v y).mpr hb.symm, hy⟩⟩
  have hm : (G.neighborFinset x ∩ Y).card ≤ ∑ v ∈ U, (f v).card :=
    (card_le_card sub).trans card_biUnion_le
  unfold degOn
  exact_mod_cast hm

/-- Bound the number of columns reached from a row with few retained memberships. -/
private lemma row_degree (H : Core G X Y S c) (cov : Covered G)
    (hd : 0 ≤ D) (ht : 0 ≤ T) {x : V} (hx : x ∈ X) (hk : degOn G x R ≤ k)
    (hR : ∀ v ∈ S, G.Adj x v → v ∈ R → degOn G v Y ≤ T)
    (hS : ∀ v ∈ S, G.Adj x v → v ∉ R → degOn G v Y ≤ D) :
    degOn G x Y ≤ k * T + S.card * D := by
  let U := G.neighborFinset x ∩ S
  have hsub : U.filter (· ∈ R) ⊆ G.neighborFinset x ∩ R := by
    intro v hv
    obtain ⟨hv, hr⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨(mem_inter.mp hv).1, hr⟩
  have hcard : ((U.filter (· ∈ R)).card : ℝ) ≤ k :=
    le_trans (Nat.cast_le.mpr (card_le_card hsub)) hk
  calc
    _ ≤ ∑ v ∈ U, degOn G v Y := row_cover H cov hx
    _ ≤ ∑ v ∈ U, ((if v ∈ R then T else 0) + D) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨ha, hs⟩ := mem_inter.mp hv
      have hadj := (G.mem_neighborFinset x v).mp ha
      split
      · exact le_add_of_le_of_nonneg (hR v hs hadj ‹_›) hd
      · simpa only [zero_add] using hS v hs hadj ‹_›
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hcard ht)
        (mul_le_mul_of_nonneg_right (degOn_le_card G x S) hd)

/-- After charging rows incident to small X-sides, each remaining row either
has at least k+1 memberships or contributes at least the stated gap to the misses. -/
theorem row_bound (H : Core G X Y S c) (cov : Covered G) (hr : R ⊆ S)
    (hd : 0 ≤ D) (ht : 0 ≤ T) (he : 0 ≤ E)
    (discard : ∀ v ∈ S, v ∉ R → degOn G v X ≤ D ∨ degOn G v Y ≤ D)
    (keep : ∀ v ∈ R, degOn G v X ≤ E ∨ degOn G v Y ≤ T)
    (gap : 0 ≤ (Y.card : ℝ) - k * T - S.card * D) :
    (((k : ℝ) + 1) * ((X.card : ℝ) - S.card * (D + E)) - (∑ v ∈ R, degOn G v X)) *
      ((Y.card : ℝ) - k * T - S.card * D) ≤ ((k : ℝ) + 1) * misses G X Y := by
  let B := S.filter fun v => degOn G v X ≤ D + E
  let g := (Y.card : ℝ) - k * T - S.card * D
  let j := (k : ℝ) + 1
  have hj : 0 ≤ j := by unfold j; positivity
  have hB : ∑ x ∈ X, degOn G x B ≤ S.card * (D + E) := by
    rw [sum_degOn_comm]
    have hb := sum_le_card_nsmul B (fun v => degOn G v X) (D + E)
      (fun _ hv => (mem_filter.mp hv).2)
    rw [nsmul_eq_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset _ S))) (add_nonneg hd he))
  have row (x : V) (hx : x ∈ X) :
      (j * (1 - degOn G x B) - degOn G x R) * g ≤ j * (Y.card - degOn G x Y) := by
    have hpos := mul_nonneg hj (sub_nonneg.mpr (degOn_le_card G x Y))
    have hle : j * (1 - degOn G x B) - degOn G x R ≤ j :=
      (sub_le_self _ (degOn_nonneg G x R)).trans
        (mul_le_of_le_one_right hj (sub_le_self _ (degOn_nonneg G x B)))
    by_cases hb : 1 ≤ degOn G x B
    · have hneg : j * (1 - degOn G x B) - degOn G x R ≤ 0 :=
        sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hj (sub_nonpos.mpr hb)).trans
          (degOn_nonneg G x R))
      exact (mul_nonpos_of_nonpos_of_nonneg hneg gap).trans hpos
    have hlarge (v : V) (hs : v ∈ S) (ha : G.Adj x v) : D + E < degOn G v X := by
      by_contra! h
      have hv : v ∈ G.neighborFinset x ∩ B :=
        mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr ha, mem_filter.mpr ⟨hs, h⟩⟩
      apply hb
      unfold degOn
      exact_mod_cast (show 1 ≤ (G.neighborFinset x ∩ B).card from card_pos.mpr ⟨v, hv⟩)
    by_cases hk : degOn G x R ≤ k
    · have hdeg := row_degree H cov hd ht hx hk
        (fun v _ ha hv => (keep v hv).resolve_left
          (not_le.mpr (lt_of_le_of_lt (le_add_of_nonneg_left hd) (hlarge v (hr hv) ha))))
        (fun v hs ha hv => (discard v hs hv).resolve_left
          (not_le.mpr (lt_of_le_of_lt (le_add_of_nonneg_right he) (hlarge v hs ha))))
      exact (mul_le_mul_of_nonneg_right hle gap).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hdeg]) hj)
    · have hhigh : j ≤ degOn G x R := by
        have hn : k < (G.neighborFinset x ∩ R).card := Nat.cast_lt.mp (lt_of_not_ge hk)
        unfold j degOn
        exact_mod_cast Nat.add_one_le_of_lt hn
      have hneg : j * (1 - degOn G x B) - degOn G x R ≤ 0 :=
        sub_nonpos.mpr ((mul_le_of_le_one_right hj
          (sub_le_self _ (degOn_nonneg G x B))).trans hhigh)
      exact (mul_nonpos_of_nonpos_of_nonneg hneg gap).trans hpos
  calc
    _ ≤ (j * (X.card - ∑ x ∈ X, degOn G x B) - (∑ x ∈ X, degOn G x R)) * g := by
      rw [sum_degOn_comm G R X]
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hB) hj) le_rfl) gap
    _ = ∑ x ∈ X, (j * (1 - degOn G x B) - degOn G x R) * g := by
      rw [← sum_mul, sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
        mul_one]
    _ ≤ ∑ x ∈ X, j * (Y.card - degOn G x Y) := sum_le_sum row
    _ = _ := by rw [← mul_sum]; rfl

end
end KiwiLean.P7a
