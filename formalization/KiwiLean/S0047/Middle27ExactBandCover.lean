import KiwiLean.S0047.Middle27ExactBandInventory
namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Seven
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
/-- Every admissible pair of literal prefix widths occurs in the retained list, not
just in an existentially chosen equivalent witness ledger. -/
theorem exact_width_represented {x y : ℕ} (lo : 2 ≤ x) (hi : x ≤ 12) (sorted : y ≤ x)
    (pos : 0 < y) (thin : x ≤ max 2 y + 3) : (x,y) ∈ literalBands.map widthKey := by
  have all : ∀ i j : Fin 13, 2 ≤ i.val → j.val ≤ i.val → 0 < j.val →
      i.val ≤ max 2 j.val + 3 → (i.val,j.val) ∈ literalBands.map widthKey := by decide +kernel
  exact all ⟨x,by omega⟩ ⟨y,by omega⟩ lo sorted pos thin

private theorem left_hit {α β : Type} {r : α} {xs : List α} {ys : List β}
    (size : xs.length = ys.length) (mem : r∈xs) : ∃ q, (r,q) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons a xs ih =>
    cases ys with
    | nil => simp at size
    | cons h hs =>
      rcases List.mem_cons.mp mem with eq|tail
      · subst r
        exact ⟨h,List.mem_cons_self⟩
      · obtain ⟨q,hq⟩ := ih (ys:=hs) (by simpa using size) tail
        exact ⟨q,List.mem_cons_of_mem _ hq⟩

/-- A genuine Young diagram in the tall, narrow part of S27 selects an actual
physical row and tag of the original 42-band inventory. -/
theorem actual_band_row {μ : YoungDiagram} (t : Tableau 27 μ)
    (height : 7 ≤ μ.colLen 0) (wide : 2 ≤ μ.rowLen 0)
    (thin : μ.rowLen 0 ≤ max 2 (μ.rowLen 1)+3) :
    ∃ b ∈ literalBands, ∃ l q,
      μ.rowLens = b.1::b.2.1::l ∧ (l,q) ∈ (rowTail b).zip b.2.2 := by
  have area : μ.card = 27 := by simpa using (Fintype.card_congr t).symm
  have small : μ.rowLen 0 ≤ 12 := by
    have M := rowPrefix_le_card μ 7
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at M
    have pos (j : ℕ) (hj : j ≤ 6) : 0 < μ.rowLen j :=
      mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : j < μ.colLen 0))
    have := pos 2 (by decide)
    have := pos 3 (by decide)
    have := pos 4 (by decide)
    have := pos 5 (by decide)
    have := pos 6 (by decide)
    omega
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ μ.colLen 0)
  let l := (List.range k).map (fun i => μ.rowLen (2+i))
  have rows : μ.rowLens = μ.rowLen 0::μ.rowLen 1::l := by
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    rfl
  have second := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 0))
  obtain ⟨b,hb,keys⟩ := List.mem_map.mp (exact_width_represented wide small (μ.rowLen_anti _ _ (by decide)) second thin)
  have X : b.1 = μ.rowLen 0 := congrArg Prod.fst keys
  have Y : b.2.1 = μ.rowLen 1 := congrArg Prod.snd keys
  rw [←X,←Y] at rows
  have mem : l ∈ rowTail b := suffix_mem area height rows
  obtain ⟨q,hq⟩ := left_hit (physical_band_inventory.2.2 b hb).1 mem
  exact ⟨b,hb,l,q,rows,hq⟩

#print axioms exact_width_represented
#print axioms actual_band_row
end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
