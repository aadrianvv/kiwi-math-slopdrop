import KiwiLean.S0047.EnlargedTwistedSlimReserve
import KiwiLean.S0047.EnlargedDemandPalette
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl ShortTail
def slimHead (K m r:ℕ) : List ℕ :=
  if K=2 then [2*m-1+r] else [m+r/2-1,m+r/2+r%2]
def slimPalette (K m r:ℕ):List ℕ:=slimHead K m r++Demand.middle 2 (m-4)

theorem slim_palette_budget {K m r:ℕ} (hm:22≤m) (R:2*r≤3*m+4) (Khi:K≤5):
    (slimPalette K m r).sum=(staircase m).card+r-3 ∧ 
    ∀v∈slimPalette K m r,v*K≤(staircase m).card+r-3:=by
  obtain ⟨_,two,five⟩:=slim_area_budget hm R
  let l:=m-4
  have E:2+l+2=m:=by dsimp only [l];omega
  have A:triangle m=triangle (2+l)+(2+l+1)+(2+l+2):=by
    rw [←E,show 2+l+2=2+l+1+1 by omega,triangle_succ,triangle_succ]
  have M:=Demand.middle_mass 2 l
  have card:(staircase m).card=triangle m:=by rw [staircase_card];rfl
  change _+(3:ℕ)=_ at M
  constructor
  · rw [slimPalette,List.sum_append,card]
    dsimp only [slimHead]
    split_ifs <;>simp only [List.sum_cons,List.sum_nil,Nat.add_zero] <;>change _+ (Demand.middle 2 l).sum=_ <;>omega
  · intro v hv
    have B:v∈slimHead K m r ∨ v∈Demand.middle 2 l:=List.mem_append.mp hv
    by_cases he:K=2
    · subst K
      have bound:v≤2*m-1+r:=by
        rcases B with t|t
        · have eq:v=2*m-1+r:=by simpa [slimHead] using t
          exact eq.le
        · have V:=Demand.middle_bounds 2 l v t;omega
      exact (Nat.mul_le_mul_right 2 bound).trans (by omega)
    · have bound:v≤m+r/2+r%2:=by
        rcases B with t|t
        · have eq:v=m+r/2-1 ∨ v=m+r/2+r%2:=by simpa [slimHead,he] using t
          omega
        · have V:=Demand.middle_bounds 2 l v t;omega
      exact (Nat.mul_le_mul bound Khi).trans (by omega)
#print axioms slim_palette_budget
end
end KiwiLean.S0047.ColumnLR
