import KiwiLean.S0047.EnlargedFiveRowLayout
/-! An actual layout for every sorted tail with these five leading rows
whenever the single scalar Hall certificate passes. This is a sufficient
test on one header, rather than an enumeration of all tails or characters. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail ShortTail.Greedy Shape
theorem both_of_five_row_majorant {m r f b c q v:ℕ} (μ:YoungDiagram)
    (hm:10≤m) (area:μ.card=(staircase m).card+2*r)
    (l:List ℕ) (rows:μ.rowLens=f::b::c::q::v::l) (six:6≤f) (vp:0<v)
    (enough:f+b+c+q+v≤triangle m+r)
    (budget:max 4 v*(r+4)≤4*(triangle m+r-f-b-c-q-v+r))
    (checks:∀a k,a≤4→k≤(Demand.other m).length→depthFourHall m r f b c q v a k=true):
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ:=by
  have ord:=μ.rowLens_sorted.pairwise
  rw [rows] at ord
  have upper:∀z∈l,z≤v:=fun z hz=>(List.pairwise_cons.mp ord.of_cons.of_cons.of_cons.of_cons).1 z hz
  have S:=μ.sum_rowLens_eq_card
  rw [rows,area,staircase_card] at S
  change f+(b+(c+(q+(v+l.sum))))=triangle m+2*r at S
  have eq:l.sum=triangle m+r-f-b-c-q-v+r:=by omega
  have clip:=clip_budget l (le_max_left 4 v) (fun z hz=>le_trans (upper z hz) (le_max_right 4 v))
  rw [←eq] at budget
  have avail:r+4≤(l.map (min 4)).sum:=Nat.le_of_mul_le_mul_left (le_trans budget clip) (by omega)
  obtain ⟨ys,F,E,H,Z⟩:=admissible_load (l.map (min 4)) r
    (ord.of_cons.of_cons.of_cons.of_cons.of_cons.map (min 4) (fun _ _ h=>by omega))
    (by intro i hi;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hi;exact min_le_left _ _) (by split <;>omega)
  apply both_of_five_row_layout μ hm area l rows six vp ys F E H Z
  obtain ⟨mass,bound⟩:=remain_data F v upper
  have siz:(remain l ys).sum=triangle m+r-f-b-c-q-v:=by omega
  intro a k ha hk
  have K:=of_decide_eq_true (checks a k ha hk)
  have tail:=depth_four_tail_bound (remain l ys) vp bound siz (t:=a+k)
  unfold fiveRowCut
  omega
#print axioms both_of_five_row_majorant
end
end KiwiLean.S0047.ColumnLR
