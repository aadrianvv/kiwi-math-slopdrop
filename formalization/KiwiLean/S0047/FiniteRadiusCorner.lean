import KiwiLean.S0047.FiniteSixtyOneSource

/-! A simultaneous pair-capacity bound for radii one and two. -/
namespace KiwiLean.S0047.FiniteCore.Radius
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked TwelveResidual YoungDiagram TenWide
set_option maxHeartbeats 1500000

private theorem broad {μ : YoungDiagram} (size : 57 ≤ μ.card)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (height : 5 ≤ μ.colLen 0)
    (width : 19 ≤ μ.rowLen 0) (B : 3 ≤ μ.colLen 1) (D : 2 ≤ μ.colLen 2) :
    Flexible μ 2 := by
  by_contra miss
  have P : rowPrefix μ 1 = μ.rowLen 0 := by simp [rowPrefix]
  have W : rowPrefix μ 1 ≤ 23 := by
    by_contra! h
    refine miss (shifted (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) B D
      (Or.inl h) ?_)
    change 2 ≤ (μ.colLen 0-1)/2+0
    omega
  have X := (original (r:=2) (by decide : 1 ≤ 1) (by decide) le_rfl (by decide) H N
    (Or.inr ⟨by omega,by omega,B⟩)).resolve_left miss
  have Y := corner_bound (by decide : 0 < 1) W 8
  have Z : 3 ≤ μ.colLen 8 := by omega
  have := last_row_bound μ.transpose 8
  rw [rowLen_transpose] at this
  omega

private theorem two_cross {μ : YoungDiagram} (size : 57 ≤ μ.card)
    (lo : 5 ≤ μ.colLen 0) (hi : μ.colLen 0 ≤ 7)
    (width : μ.rowLen 0 ≤ 18) (cross : 19 ≤ rowPrefix μ 2) :
    Flexible μ 2 := by
  have W : rowPrefix μ 1 ≤ 18 := by simpa [rowPrefix] using width
  have X := corner_bound (by decide : 0 < 1) W 1
  have Y := corner_bound (by decide : 0 < 1) W 2
  have Z := corner_bound (by decide : 0 < 1) W 3
  have L := μ.colLen_anti 0 1 (by decide)
  have M := μ.colLen_anti 1 2 (by decide)
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,rowLen_transpose] at X Y Z
  have c : 3 ≤ μ.colLen 2 := by omega
  have d : 2 ≤ μ.colLen 3 := by omega
  apply shifted (by decide : 1 ≤ 2) (by decide) (by decide) (by decide) c d
  · by_cases high : 24 ≤ rowPrefix μ 2
    · exact Or.inl high
    have I := corner_bound (by decide : 0 < 2) (by omega : rowPrefix μ 2 ≤ 23) 2
    have J := corner_bound (by decide : 0 < 2) (by omega : rowPrefix μ 2 ≤ 23) 3
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,rowLen_transpose] at I J
    exact Or.inr ⟨cross,by omega,by rw [show 2+1 = 3 by decide];omega⟩
  change 2 ≤ (μ.colLen 0-2)/2+((μ.colLen 1-2)/2+0)
  omega

theorem corner_two {μ : YoungDiagram} (size : 57 ≤ μ.card)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (high : 24 ≤ rowPrefix μ 4)
    (height : 5 ≤ μ.colLen 0) (B : 3 ≤ μ.colLen 1) (D : 2 ≤ μ.colLen 2) :
    Flexible μ 2 := by
  by_cases wide : 19 ≤ μ.rowLen 0
  · exact broad size H N height wide B D
  by_cases tall : 8 ≤ μ.colLen 0
  · apply shifted (by decide : 1 ≤ 4) le_rfl (by decide) (by decide) B D (Or.inl high)
    change 2 ≤ (μ.colLen 0-4)/2+0
    omega
  by_cases two : 19 ≤ rowPrefix μ 2
  · exact two_cross size height (by omega) (by omega) two
  by_cases three : 19 ≤ rowPrefix μ 3
  · have U := corner_bound (by decide : 0 < 2) (by omega : rowPrefix μ 2 ≤ 18) 3
    have A := μ.colLen_anti 0 1 (by decide)
    have C := μ.colLen_anti 1 2 (by decide)
    have L := μ.colLen_anti 2 3 (by decide)
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,rowLen_transpose] at U
    apply shifted (by decide : 1 ≤ 3) (by decide) (by decide) (by decide)
      (by omega : 3 ≤ μ.colLen 2) (by omega : 2 ≤ μ.colLen 3)
      (Or.inr ⟨three,by omega,by rw [show 2+1 = 3 by decide];omega⟩)
    change 2 ≤ (μ.colLen 0-3)/2+((μ.colLen 1-3)/2+0)
    omega
  have A := μ.rowLen_anti 0 1 (by decide)
  have C := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at high three
  have w : rowPrefix μ 1 ≤ 6 := by simp [rowPrefix];omega
  have X := corner_bound (by decide : 0 < 1) w 0
  simp only [rowPrefix,Finset.sum_range_zero] at X
  omega

theorem second_two {μ : YoungDiagram} (size : 57 ≤ μ.card) (H : (2,0) ∈ μ)
    (N : (1,1) ∈ μ) (high : 24 ≤ rowPrefix μ 4)
    (height : 8 ≤ μ.colLen 0) (second : μ.colLen 1 = 2) :
    Flexible μ 2 := by
  obtain band|upper := original (r:=2) (by decide : 1 ≤ 4) le_rfl (by decide : 1 ≤ 8)
    (by decide) H N (Or.inl high)
  · exact band
  have P := corner_equality μ 1
  rw [second] at P
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,rowLen_transpose] at P
  have R := μ.rowLen_anti 0 1 (by decide)
  have upper' : μ.colLen 0 ≤ 12 := by simpa [rowPrefix] using upper
  have W : 24 ≤ rowPrefix μ 1 := by simp [rowPrefix];omega
  have wide : 2 ≤ μ.rowLen 0 := by omega
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le wide
  let l := (List.range k).map (fun i => μ.colLen (2+i))
  let x := μ.colLen 0-3
  have eq : μ.transpose.rowLens = (x+3)::(0+2)::l := by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map]
    change μ.colLen 0::μ.colLen 1::l = _
    rw [second,show x+3 = μ.colLen 0 by dsimp [x];omega]
  have target : μ = columnShape ((x+3)::(0+2)::l) := by rw [←eq,Shape.original_columns]
  refine ⟨1,1,x,0,l,by decide,by decide,by decide,by decide,target,?_,?_⟩
  · have L := reserve_at x 0 l 1
    rw [←target] at L
    omega
  apply le_trans _ (prefix_room_at ..)
  change 2 ≤ (x-1)/2+0
  dsimp [x]
  omega

#print axioms corner_two
#print axioms second_two
end
end KiwiLean.S0047.FiniteCore.Radius
