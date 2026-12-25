import KiwiLean.S0047.EnlargedAdaptiveArea
/-! The canonical minimal crossing row count and maximal admissible
short width occur among four arithmetic choices. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

lemma sum_take_rows (μ:YoungDiagram) (q:ℕ):(μ.rowLens.take q).sum=rowPrefix μ q:=by
  by_cases H:q≤μ.colLen 0
  · rw [YoungDiagram.rowLens,←List.map_take,List.take_range,min_eq_left H]
    unfold rowPrefix
    rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  · rw [List.take_of_length_le (by rw [YoungDiagram.length_rowLens];omega),μ.sum_rowLens_eq_card,
        rowPrefix_eq_card μ (by omega)]

def bandDepth (m d:ℕ):ℕ:=min 8 ((2*m-1-7-d)/d)

theorem depth_ok {m d:ℕ} (hm:10≤m) (dp:0<d) (du:d≤4):
    0<bandDepth m d ∧ bandDepth m d≤8 ∧ d*bandDepth m d+7+d≤2*m-1:=by
  unfold bandDepth
  interval_cases d <;>omega

theorem crossing_index {μ:YoungDiagram} {m:ℕ} (W:2*m+4≤rowPrefix μ 4):
    ∃ d:ℕ,0<d ∧ d≤4 ∧ 2*m+4≤rowPrefix μ d ∧
        (d=1 ∨ rowPrefix μ (d-1)≤2*m+3):=by
  by_cases a:2*m+4≤rowPrefix μ 1
  · exact ⟨1,by decide,by decide,a,Or.inl rfl⟩
  by_cases b:2*m+4≤rowPrefix μ 2
  · exact ⟨2,by decide,by decide,b,Or.inr (by change rowPrefix μ 1≤_;omega)⟩
  by_cases c:2*m+4≤rowPrefix μ 3
  · exact ⟨3,by decide,by decide,c,Or.inr (by change rowPrefix μ 2≤_;omega)⟩
  exact ⟨4,by decide,by decide,W,Or.inr (by change rowPrefix μ 3≤_;omega)⟩

#print axioms sum_take_rows
#print axioms depth_ok
end
end KiwiLean.S0047.Marked
