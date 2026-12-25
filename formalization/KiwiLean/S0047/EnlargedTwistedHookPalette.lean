import KiwiLean.S0047.EnlargedDemandPalette
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl ShortTail
def hookPalette (k m r:ℕ):List ℕ:=
  [m+r/2-1,m+r/2+r%2]++Demand.middle (m-k) (k-2)++Demand.middle k (m-2*k)

theorem hook_palette {m k r:ℕ} (hm:22≤m) (hk:4≤k) (fit:2*k+2≤m) (ke:k%2=0)
    (even:m%2=0) (R:2*r≤3*m+4):
    (hookPalette k m r).length=2*m-2*k-2 ∧ (hookPalette k m r).sum+triangle k=triangle m+r ∧
    ∀v∈hookPalette k m r,0<v ∧ v≤2*m:=by
  let a:=m-k;let b:=k-2;let d:=m-2*k
  have E:a+b=m-2:=by dsimp only [a,b];omega
  have F:k+d=a:=by dsimp only [d,a];omega
  have P:b%2=0:=by dsimp only [b];omega
  have Q:d%2=0:=by dsimp only [d];omega
  have L:=Demand.middle_len a b; have J:=Demand.middle_len k d
  have A:=Demand.middle_mass a b; have B:=Demand.middle_mass k d
  have M:triangle m=triangle (m-2)+(m-1)+m:=by
    calc triangle m=triangle ((m-2)+1+1):=congrArg triangle (by omega)
         _=triangle (m-2)+((m-2)+1)+((m-2)+1+1):=by rw [triangle_succ,triangle_succ]
         _=_:=by omega
  rw [E] at A;rw [F] at B
  constructor
  · rw [hookPalette,List.length_append,List.length_append]
    change 2+(Demand.middle a b).length+(Demand.middle k d).length=_
    dsimp only [a,b,d] at *;omega
  constructor
  · rw [hookPalette,List.sum_append,List.sum_append]
    change ((m+r/2-1+(m+r/2+r%2+0))+(Demand.middle a b).sum)+(Demand.middle k d).sum+triangle k=_
    omega
  · intro v hv
    have H:v∈[m+r/2-1,m+r/2+r%2]++Demand.middle a b ∨ v∈Demand.middle k d:=List.mem_append.mp hv
    rcases H with h|h
    · rcases List.mem_append.mp h with h|h
      · simp at h;omega
      · have T:=Demand.middle_bounds a b v h;dsimp only [a,b] at *;omega
    · have T:=Demand.middle_bounds k d v h;dsimp only [d] at *;omega
#print axioms hook_palette
end
end KiwiLean.S0047.ColumnLR
