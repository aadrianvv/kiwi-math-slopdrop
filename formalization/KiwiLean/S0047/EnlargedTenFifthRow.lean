import KiwiLean.S0047.EnlargedTenShortCorner

/-! In the depth-three branch only the fifth row needs to have length
at most six. At the endpoint b=9, the first two rows must have the
same length, so the first row contributes a separate three cells. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked ShortTail TwelveResidual YoungDiagram

private def lower (r a k : ℕ) :=
  let t := a+k
  if t ≤ 6 then min (concentrated 6 t (37+r)) (min t 3 + concentrated 6 t (31+r))
  else 49+r-r%2-(6-k)-3*(9-t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table : ∀ i : Fin 11, ∀ a : Fin 5, ∀ k : Fin 10,
    bound (Demand.marked 10 (i.val+7)) (Demand.marked 10 (i.val+7)) a +
      bound (Demand.other 10) [8,4,3,3,3,3,2,2,2] k ≤ lower (i.val+7) a k := by decide +kernel

set_option maxHeartbeats 600000 in
private theorem cuts {r f b c q v : ℕ} (rem : List ℕ)
    (rp : 7 ≤ r) (ru : r ≤ 17) (bf : b ≤ f) (small : f+b ≤ 18)
    (bl : 7 ≤ b) (cb : c ≤ b) (qb : q ≤ b) (vu : v ≤ 6)
    (mass : f+b+c+q+v+rem.sum = 55+r) (cap : ∀ i ∈ rem, i ≤ v)
    (a k : ℕ) (ha : a ≤ 4) (hk : k ≤ (Demand.other 10).length) :
    RowCuts r f b c q v rem a k := by
  change k ≤ 9 at hk
  have K := table ⟨r-7,by omega⟩ ⟨a,by omega⟩ ⟨k,by omega⟩
  simp only [Nat.sub_add_cancel rp] at K
  apply K.trans
  dsimp only [lower]
  split
  · rename_i h
    by_cases H : b ≤ 8
    · have T := clipped_area_bound ((f-6)::min 6 b::min 6 c::min 6 q::rem)
        (by decide : 0 < 6) h
        (by intro i hi;simp only [List.mem_cons] at hi;rcases hi with rfl|rfl|rfl|rfl|hi <;>
              first | omega | exact (cap i hi).trans vu)
        (by simp only [List.sum_cons];omega : 37+r ≤ ((f-6)::min 6 b::min 6 c::min 6 q::rem).sum)
      simp only [List.map_cons,List.sum_cons,←min_assoc,min_eq_left h] at T
      omega
    · have T := clipped_area_bound (min 6 b::min 6 c::min 6 q::rem)
        (by decide : 0 < 6) h
        (by intro i hi;simp only [List.mem_cons] at hi;rcases hi with rfl|rfl|rfl|hi <;>
              first | omega | exact (cap i hi).trans vu)
        (by simp only [List.sum_cons];omega : 31+r ≤ (min 6 b::min 6 c::min 6 q::rem).sum)
      simp only [List.map_cons,List.sum_cons,←min_assoc,min_eq_left h] at T
      omega
  · have eq : rem.map (min (a+k)) = rem := by
      conv_rhs => rw [←List.map_id rem]
      exact List.map_congr_left (fun i hi => min_eq_right ((cap i hi).trans (by omega)))
    rw [eq]
    omega

theorem fifth_row {μ : YoungDiagram} {r : ℕ} (rp : 7 ≤ r) (ru : r ≤ 17)
    (area : μ.card = 55+2*r) (height : 5 ≤ μ.colLen 0)
    (small : rowPrefix μ 2 ≤ 18) (bl : 7 ≤ μ.rowLen 1) (vu : μ.rowLen 4 ≤ 6) :
    Rows μ r := by
  obtain ⟨f,b,c,q,v,l,rows⟩ := ColumnLR.first_five_of_length μ.rowLens
    (by rwa [length_rowLens])
  have head : μ.rowLen 0 = f ∧ μ.rowLen 1 = b ∧ μ.rowLen 4 = v := by
    have len : 5 ≤ μ.rowLens.length := by rw [length_rowLens];omega
    have A := μ.get_rowLens (i:=0) (h:=by omega)
    have B := μ.get_rowLens (i:=1) (h:=by omega)
    have C := μ.get_rowLens (i:=4) (h:=by omega)
    rw [←A,←B,←C]
    simp [rows]
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at small
  have pos := μ.pos_of_mem_rowLens v (by rw [rows];simp)
  have ord := μ.rowLens_sorted.pairwise
  rw [rows] at ord
  have bf : b ≤ f := (List.pairwise_cons.mp ord).1 _ (by simp)
  have tail := (List.pairwise_cons.mp ord.of_cons).1
  have cb : c ≤ b := tail _ (by simp)
  have qb : q ≤ b := tail _ (by simp)
  have cap : ∀ i ∈ l, i ≤ v := (List.pairwise_cons.mp ord.of_cons.of_cons.of_cons.of_cons).1
  have total := μ.sum_rowLens_eq_card
  rw [rows,area] at total
  simp only [List.sum_cons] at total
  have clip := clip_budget l (by decide : 4 ≤ 6) (fun i hi => (cap i hi).trans (by omega))
  obtain ⟨ys,F,M,B,P⟩ := admissible_load (l.map (min 4)) r
    (ord.of_cons.of_cons.of_cons.of_cons.of_cons.map (min 4) (fun _ _ h => by omega))
    (by intro i hi; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi; exact min_le_left _ _)
    (by split <;> omega)
  obtain ⟨mass,bound⟩ := remain_data F v cap
  exact ⟨f,b,c,q,v,l,ys,rows,by omega,pos,F,M,B,P,
    cuts _ rp ru bf (by omega) (by omega) cb qb (by omega) (by omega) bound⟩

#print axioms fifth_row
end
end KiwiLean.S0047.TenWide
