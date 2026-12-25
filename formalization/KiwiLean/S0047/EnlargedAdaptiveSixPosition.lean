import KiwiLean.S0047.EnlargedAdaptiveSixTiles
/-! Place the two nonhook reserves on the seventh and eighth true
columns, not the first two tall columns, without changing the target. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns
theorem six_real_reserves (μ:YoungDiagram) (r:ℕ) (six:11≤μ.colLen 5) (ten:8≤μ.colLen 9):
    ∃x y v, μ=columnShape ((x+3)::(y+2)::v) ∧ columnShape (sixBody r)≤columnShape (x::y::v):=by
  let c:=μ.colLen
  have wide:10≤μ.rowLen 0:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega:0<μ.colLen 9))
  obtain ⟨k,E⟩:=Nat.exists_eq_add_of_le wide
  let tail:=(List.range k).map fun i=>c (10+i)
  let pre:List ℕ:=[c 0,c 1,c 2,c 3,c 4,c 5]
  let reserve:List ℕ:=[c 6,c 7]
  let rest:=c 8::c 9::tail
  have dep:(pre++reserve)++rest=μ.transpose.rowLens:=by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map];rfl
  have moved:μ=columnShape ((reserve++pre)++rest):=by
    rw [←Shape.original_columns μ,←dep]
    exact perm_shape ((List.perm_append_comm (l₁:=pre) (l₂:=reserve)).append_right rest)
  have heavy (i:ℕ) (I:i≤5):11≤c i:=six.trans (μ.colLen_anti i 5 I)
  have room (i:ℕ) (I:i≤9):8≤c i:=ten.trans (μ.colLen_anti i 9 I)
  have G:=room 6 (by decide); have H:=room 7 (by decide)
  refine ⟨c 6-3,c 7-2,pre++rest,?_,?_⟩
  · have eq:c 6-3+3=c 6:=by omega
    have eq':c 7-2+2=c 7:=by omega
    rw [eq,eq'];exact moved
  · exact six_subshape r _ _ _ _ _ _ _ _ _ _ tail
      (heavy 0 (by decide)) (heavy 1 (by decide)) (heavy 2 (by decide)) (heavy 3 (by decide))
      (heavy 4 (by decide)) six G H (room 8 (by decide)) ten
#print axioms six_real_reserves
end
end KiwiLean.S0047.Marked
