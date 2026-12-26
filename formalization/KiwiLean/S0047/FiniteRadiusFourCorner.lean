import KiwiLean.S0047.FiniteRadiusOptimal
import KiwiLean.S0047.EnlargedTenSecondCorner

/-! At radius four a failure of all depth-one through depth-four
cuts forces four spare columns of height exactly two. -/
namespace KiwiLean.S0047.FiniteCore.Radius
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked TwelveResidual YoungDiagram TenWide
set_option maxHeartbeats 1500000

private theorem broad_four {μ : YoungDiagram} (height : 5 ≤ μ.colLen 0)
    (wide : 19 ≤ μ.rowLen 0) (third : 6 ≤ μ.rowLen 2) : Flexible μ 4 := by
  have B : 3 ≤ μ.colLen 5 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr third)
  have C := μ.colLen_anti 4 5 (by decide)
  have D := μ.colLen_anti 3 4 (by decide)
  have E := μ.colLen_anti 2 3 (by decide)
  have F := μ.colLen_anti 1 2 (by decide)
  obtain ⟨k,K⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ μ.rowLen 0)
  let t := (List.range k).map (fun i => μ.colLen (6+i))
  let l := μ.colLen 2::μ.colLen 3::μ.colLen 4::μ.colLen 5::t
  let x := μ.colLen 0-3
  let y := μ.colLen 1-2
  have eq : μ.transpose.rowLens = (x+3)::(y+2)::l := by
    rw [←true_columns,K,List.range_add,List.map_append,List.map_map]
    change μ.colLen 0::μ.colLen 1::l = _
    rw [show x+3 = μ.colLen 0 by dsimp [x];omega, show y+2 = μ.colLen 1 by dsimp [y];omega]
  have target : μ = columnShape ((x+3)::(y+2)::l) := by rw [←eq,Shape.original_columns]
  refine ⟨1,6,x,y,l,by decide,by decide,by decide,by decide,target,?_,?_⟩
  · have R := reserve_zero_loss (by unfold x;omega : 1 ≤ x) (by unfold y;omega : 1 ≤ y) l
    rw [←target] at R
    rw [←R]
    simpa [rowPrefix] using wide
  apply le_trans _ (prefix_room_at ..)
  change 4 ≤ (x-1)/2+((y-1)/2+((μ.colLen 2-1)/2+((μ.colLen 3-1)/2+
    ((μ.colLen 4-1)/2+((μ.colLen 5-1)/2+0)))))
  omega

private theorem squeeze {μ : YoungDiagram} (size : μ.card = 63)
    (high : 24 ≤ rowPrefix μ 4) (width : μ.rowLen 0 ≤ 18)
    (B : 3 ≤ μ.colLen 1) (D : 2 ≤ μ.colLen 2) (miss : ¬ Flexible μ 4) :
    Corner μ 4 := by
  have height : μ.colLen 0 ≤ 11 := by
    by_contra! h
    apply miss
    apply shifted (by decide : 1 ≤ 4) le_rfl (by decide) (by decide) B D (Or.inl high)
    change 4 ≤ (μ.colLen 0-4)/2+0
    omega
  have W : rowPrefix μ 1 ≤ 18 := by simpa [rowPrefix] using width
  have X := corner_bound (by decide : 0 < 1) W 1
  have Y := corner_bound (by decide : 0 < 1) W 2
  have Z := corner_bound (by decide : 0 < 1) W 3
  have L := μ.colLen_anti 0 1 (by decide)
  have M := μ.colLen_anti 1 2 (by decide)
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,rowLen_transpose] at X Y Z
  have c : 3 ≤ μ.colLen 2 := by omega
  have d : 2 ≤ μ.colLen 3 := by omega
  refine ⟨width,height,?_,by omega,c,d⟩
  by_contra! h
  apply miss
  apply shifted (by decide : 1 ≤ 4) le_rfl (by decide) (by decide) c d (Or.inl high)
  change 4 ≤ (μ.colLen 0-4)/2+((μ.colLen 1-4)/2+0)
  omega

theorem corner_four {μ : YoungDiagram} (size : μ.card = 63)
    (high : 24 ≤ rowPrefix μ 4) (height : 5 ≤ μ.colLen 0)
    (first : μ.rowLen 0 ≤ μ.rowLen 1+7) (second : μ.rowLen 1 ≤ μ.rowLen 2+3) :
    Flexible μ 4 := by
  by_cases wide : 19 ≤ μ.rowLen 0
  · exact broad_four height wide (by omega)
  have top := μ.rowLen_anti 1 2 (by decide)
  have tail := μ.rowLen_anti 2 3 (by decide)
  have y : 5 ≤ μ.rowLen 1 := by
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at high
    omega
  have H : (2,0) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
  have N : (1,1) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
  have B : 3 ≤ μ.colLen 1 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 1 < μ.rowLen 2))
  have D : 2 ≤ μ.colLen 2 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 2 < μ.rowLen 1))
  by_contra miss
  have co := squeeze size high (by omega) B D miss
  have L := μ.colLen_anti 0 1 (by decide)
  have M := μ.colLen_anti 1 2 (by decide)
  have R := μ.colLen_anti 2 3 (by decide)
  by_cases two : 19 ≤ rowPrefix μ 2
  · obtain ⟨P,X,Y⟩ := (second_corner (r:=4) (by decide) size H N two co).resolve_left miss
    have I := μ.colLen_anti 3 4 (by decide)
    have J := μ.colLen_anti 4 5 (by decide)
    obtain ⟨_,a,b,_,_,_⟩ := co
    have cross : 24 ≤ rowPrefix μ 2 := by
      by_contra! h
      have := Y (by omega)
      simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,rowLen_transpose] at P
      omega
    apply miss
    apply shifted (by decide : 1 ≤ 2) (by decide) (by decide) (by decide)
      (by omega : 3 ≤ μ.colLen 4) (by omega : 2 ≤ μ.colLen 5) (Or.inl cross)
    change 4 ≤ (μ.colLen 0-2)/2+((μ.colLen 1-2)/2+((μ.colLen 2-2)/2+((μ.colLen 3-2)/2+0)))
    omega
  obtain ⟨_,a,b,_,_,_⟩ := co
  by_cases three : 19 ≤ rowPrefix μ 3
  · have F := (third_corner (r:=4) (by decide) size H N (by omega) three).resolve_left miss
    omega
  have A := μ.rowLen_anti 0 1 (by decide)
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at high three
  have W : rowPrefix μ 1 ≤ 6 := by simp [rowPrefix];omega
  have X := corner_bound (by decide : 0 < 1) W 1
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,rowLen_transpose] at X
  omega

#print axioms corner_four
end
end KiwiLean.S0047.FiniteCore.Radius
