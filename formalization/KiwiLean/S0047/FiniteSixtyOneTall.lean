import KiwiLean.S0047.FiniteSixtyOneTips
import KiwiLean.S0047.FiniteSixtyOneCorner

/-! All narrow targets from height seven at the actual degree-61 witness. -/
namespace KiwiLean.S0047.FiniteCore.SixtyOne
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked TwelveResidual YoungDiagram TenWide Shape
set_option maxHeartbeats 1500000

theorem second_band {μ : YoungDiagram} (t : Tableau 61 μ) (H : (2,0) ∈ μ)
    (N : (1,1) ∈ μ) (high : 24 ≤ rowPrefix μ 4)
    (height : 10 ≤ μ.colLen 0) (second : μ.colLen 1 = 2) :
    Flexible μ 3 := by
  obtain band|upper := original (r:=3) (by decide : 1 ≤ 4) le_rfl (by decide : 1 ≤ 8)
    (by decide) H N (Or.inl high)
  · exact band
  have P := two_rows t second
  have R := μ.rowLen_anti 0 1 (by decide)
  have upper' : μ.colLen 0 ≤ 14 := by simpa [rowPrefix] using upper
  have W : 24 ≤ rowPrefix μ 1 := by simp [rowPrefix];omega
  have wide : 2 ≤ μ.rowLen 0 := by omega
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le wide
  let l := (List.range k).map (fun i => μ.colLen (2+i))
  let x := μ.colLen 0-3
  have eq : μ.transpose.rowLens = (x+3)::(0+2)::l := by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map]
    change μ.colLen 0::μ.colLen 1::l = _
    rw [second,show x+3 = μ.colLen 0 by dsimp [x];omega]
  have target : μ = columnShape ((x+3)::(0+2)::l) := by rw [←eq,original_columns]
  refine ⟨1,1,x,0,l,by decide,by decide,by decide,by decide,target,?_,?_⟩
  · have L := reserve_at x 0 l 1
    rw [←target] at L
    omega
  apply le_trans _ (prefix_room_at ..)
  change 3 ≤ (x-1)/2+0
  dsimp [x]
  omega

theorem tall {μ : YoungDiagram} (t : Tableau 61 μ) (req : ExteriorRequired μ)
    (height : 7 ≤ μ.colLen 0) (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+10) :
    Both (finiteSource 51) μ := by
  have size : μ.card = 61 := by simpa using (Fintype.card_congr t).symm
  have positive : 0 < μ.rowLen 0 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 0 < μ.colLen 0))
  by_cases small : rowPrefix μ 4 ≤ 23
  · exact low t height (by unfold ExteriorRequired at req;omega) thin small
  have high : 24 ≤ rowPrefix μ 4 := by omega
  have second : 3 ≤ μ.rowLen 1 := by
    have := μ.rowLen_anti 1 2 (by decide)
    have := μ.rowLen_anti 1 3 (by decide)
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at high
    omega
  have H : (2,0) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
  have N : (1,1) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
  have D : 2 ≤ μ.colLen 2 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr second)
  by_cases first : μ.colLen 1 = 2
  · by_cases lo : μ.colLen 0 ≤ 9
    · exact tip t first height lo
    exact band t (second_band t H N high (by omega) first)
  have B : 3 ≤ μ.colLen 1 := by have := mem_iff_lt_colLen.mp N;omega
  apply band t
  by_cases width : μ.rowLen 0 ≤ 18
  · exact narrow_corner size H N high width B D
  exact wide_corner size H N height (by omega) B D

#print axioms tall
end
end KiwiLean.S0047.FiniteCore.SixtyOne
