import KiwiLean.S0047.EnlargedShortFourthSeed
import KiwiLean.S0047.EnlargedTenThroughNine

/-! A leading short load of four, three, three keeps the fourth
and fifth Hall cuts feasible even for a full nine-by-eight rectangle.
Only the two threes must be paired. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram ShortTail TwelveResidual Shape Shape.ArmPacket

theorem signed_row_cuts {μ : YoungDiagram} {r f b c q v : ℕ} {l ys : List ℕ}
    (size : μ.card = 55+2*r) (rows : μ.rowLens = f::b::c::q::v::l)
    (hf : 6 ≤ f) (hv : 0 < v) (F : Fits ys (l.map (min 4))) (M : ys.sum = r)
    (cap : ∀ i ∈ ys, i ≤ 4) (parity : r%2=1 ∨ ∀ j, 1 ≤ j → j ≤ 3 → ys.count j%2 = 0)
    (K : ∀ a k, a ≤ 4 → k ≤ (Demand.other 10).length →
      RowCuts r f b c q v (remain l ys) a k) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  refine ColumnLR.signed_packed_rows_of_arm μ (by decide : 10 ≤ 10) l ys rows hf hv F cap
    ?_ (pack_row_cuts size rows hf hv F M K)
  rcases parity with odd|even
  · exact (arm_of_load checkedShortArmSeeds ys M cap (Or.inl odd)).2
  · exact arm_of_low_even ys M cap even

private def lower (r a k : ℕ) :=
  let t := a+k
  min t 3 + 3*min t 9 + min k 9 +
    if t ≤ 3 then 3*t+concentrated 3 t (r-7) else 10+r-(5-t)-2*(6-t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table : ∀ i : Fin 4, ∀ a : Fin 5, ∀ k : Fin 10,
    let r := 10+2*i.val
    bound (Demand.marked 10 r) (Demand.marked 10 r) a +
      bound (Demand.other 10) [8,4,3,3,3,3,2,2,2] k ≤ lower r a k := by decide +kernel

private theorem cuts {r x y z : ℕ} (rem : List ℕ)
    (rp : 10 ≤ r) (ru : r ≤ 17) (even : r%2 = 0)
    (xu : x ≤ 9) (yx : y ≤ x) (zy : z ≤ y) (zl : 6 ≤ z) (xl : 7 ≤ x)
    (mass : x+y+z+rem.sum = 20+r) (cap : ∀ i ∈ rem, i ≤ 3)
    (a k : ℕ) (ha : a ≤ 4) (hk : k ≤ (Demand.other 10).length) :
    RowCuts r 9 9 9 9 9 ((x-4)::(y-3)::(z-3)::rem) a k := by
  change k ≤ 9 at hk
  have K := table ⟨(r-10)/2,by omega⟩ ⟨a,by omega⟩ ⟨k,by omega⟩
  simp only [show 10+2*((r-10)/2) = r by omega] at K
  apply K.trans
  dsimp only [lower]
  simp only [List.map_cons,List.sum_cons,even]
  split
  · have T := clipped_area_bound rem (by decide : 0 < 3)
      (by assumption : a+k ≤ 3) cap (by omega : r-7 ≤ rem.sum)
    omega
  · have eq : rem.map (min (a+k)) = rem := by
      conv_rhs => rw [←List.map_id rem]
      exact List.map_congr_left (fun i hi => min_eq_right ((cap i hi).trans (by omega)))
    rw [eq]
    omega

set_option maxHeartbeats 600000 in
theorem even_rows {r : ℕ} {μ : YoungDiagram} (rp : 10 ≤ r) (ru : r ≤ 17)
    (even : r%2 = 0) (area : μ.card = 55+2*r) (low : rowPrefix μ 2 ≤ 18)
    (head : μ.colLen 0+μ.colLen 1+μ.colLen 2 ≤ 2*r+10)
    (height : μ.colLen 3 = 8) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  obtain ⟨x,y,z,l,rows,xu,yx,zy,zl,total,cap⟩ := eight_tall_rows area low head height
  have xl : 7 ≤ x := by
    have Q := corner_equality μ 3
    rw [height,←sum_take_rows μ 8,rows] at Q
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,rowLen_transpose,
      List.take_succ_cons,List.take_zero,List.sum_cons,List.sum_nil] at Q
    omega
  have E : l.map (min 4) = l := by
    conv_rhs => rw [←List.map_id l]
    exact List.map_congr_left (fun i hi => min_eq_right ((cap i hi).trans (by decide)))
  have ord := μ.rowLens_sorted.pairwise
  rw [rows] at ord
  have order := ord.of_cons.of_cons.of_cons.of_cons.of_cons.of_cons.of_cons.of_cons
  have room := alternate_enough l 3 order cap
  obtain ⟨ys,F,M,P⟩ := pair_fill l ((r-10)/2) order (by omega)
  have U := F.bounded cap
  have fit : Fits ys (l.map (min 4)) := by rwa [E]
  obtain ⟨mass,bound⟩ := remain_data fit 3 cap
  refine signed_row_cuts (ys:=4::3::3::ys) area rows (by decide) (by decide) ?_ ?_ ?_ (Or.inr ?_) ?_
  · exact .cons (by omega) (.cons (by omega) (.cons (by omega) fit))
  · simp only [List.sum_cons];omega
  · intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|rfl|hi <;> first | decide | exact (U i hi).trans (by decide)
  · intro j jp ju
    have H := P j jp
    interval_cases j <;> simp at * <;> omega
  · exact cuts _ rp ru even xu yx zy zl xl (by omega) bound

#print axioms signed_row_cuts
#print axioms even_rows
end
end KiwiLean.S0047.TenWide
