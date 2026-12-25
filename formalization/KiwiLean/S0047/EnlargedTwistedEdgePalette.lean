import KiwiLean.S0047.EnlargedDemandPalette
/-! Six top colours suffice in the exceptional even-index near-hook
region: keep the largest two columns separate, and balance their adjacent
predecessors. This leaves exactly 2m-10 colours including the middle. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl ShortTail
def edgePalette (m r:ℕ):List ℕ:=
  [m+r/2-1,m+r/2+r%2]++Demand.middle (m-4) 2++Demand.middle 4 (m-8)

theorem edge_palette {m r:ℕ} (hm:22≤m) (even:m%2=0) (R:2*r≤3*m+4):
    (edgePalette m r).length=2*m-10 ∧ (edgePalette m r).sum+10=triangle m+r ∧
    ∀v∈edgePalette m r,0<v ∧ v≤2*m:=by
  let l:=m-8
  let k:=m-4
  have E:4+l=k:=by dsimp only [k,l];omega
  have F:k+4=m:=by dsimp only [k];omega
  have L:=Demand.middle_len 4 l
  have P:l%2=0:=by dsimp only [l];omega
  have A:=Demand.middle_mass 4 l
  have B:=Demand.middle_mass k 2
  have S:triangle m=triangle (k+2)+(k+3)+(k+4):=by
    rw [←F,show k+4=(k+2)+1+1 by omega,triangle_succ,triangle_succ]
  rw [E,show triangle 4=10 by decide] at A
  constructor
  · rw [edgePalette,List.length_append,List.length_append]
    change 2+4+(Demand.middle 4 l).length=2*m-10
    omega
  constructor
  · rw [edgePalette,List.sum_append,List.sum_append]
    change ((m+r/2-1+(m+r/2+r%2+0))+(Demand.middle k 2).sum)+(Demand.middle 4 l).sum+10=triangle m+r
    omega
  · intro v hv
    have H:v∈[m+r/2-1,m+r/2+r%2]++Demand.middle k 2 ∨ v∈Demand.middle 4 l:=List.mem_append.mp hv
    rcases H with h|h
    · rcases List.mem_append.mp h with h|h
      · simp at h;omega
      · have T:=Demand.middle_bounds k 2 v h;omega
    · have T:=Demand.middle_bounds 4 l v h;omega
#print axioms edge_palette
end
end KiwiLean.S0047.ColumnLR
