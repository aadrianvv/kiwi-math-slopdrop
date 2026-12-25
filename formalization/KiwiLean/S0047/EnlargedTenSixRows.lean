import KiwiLean.S0047.EnlargedTenSecondCorner
import KiwiLean.S0047.EnlargedTwelveRowData

/-! The depth-four crossing, and more generally all first rows of
length at most twelve followed by rows of length at most six, admit
the same two-colour row cuts. Only the radius and subset sizes are
checked by finite arithmetic. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked ShortTail TwelveResidual YoungDiagram

private def request (r a k : ℕ) :=
  bound (Demand.marked 10 r) (Demand.marked 10 r) a +
  bound (Demand.other 10) [8,4,3,3,3,3,2,2,2] k

private def minimumLoad (r a k : ℕ) :=
  if a+k ≤ 6 then concentrated 6 (a+k) (43+r) else 49+r-r%2-(6-k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table : ∀ i : Fin 13, ∀ a : Fin 5, ∀ k : Fin 10,
    request (i.val+5) a k ≤ minimumLoad (i.val+5) a k := by decide +kernel

def RowCuts (r f b c q v : ℕ) (rem : List ℕ) (a k : ℕ) : Prop :=
  let t := a+k
  request r a k ≤ min t (f-6)+min t b+min t c+min t q+
    min k (v-r%2)+(rem.map (min t)).sum

def Rows (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (f b c q v : ℕ) (l ys : List ℕ),
    μ.rowLens = f::b::c::q::v::l ∧ 6 ≤ f ∧ 0 < v ∧
    Fits ys (l.map (min 4)) ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ j, 0 < j → ys.count j%2=0) ∧
    ∀ a k, a ≤ 4 → k ≤ (Demand.other 10).length →
      RowCuts r f b c q v (remain l ys) a k

private theorem cuts {r f b c q v : ℕ} (rem : List ℕ)
    (rp : 5 ≤ r) (ru : r ≤ 17) (six : 6 ≤ f) (fu : f ≤ 12)
    (bu : b ≤ 6) (cu : c ≤ 6) (qu : q ≤ 6) (vu : v ≤ 6)
    (mass : f+b+c+q+v+rem.sum = 55+r) (cap : ∀ i ∈ rem, i ≤ v)
    (a k : ℕ) (ha : a ≤ 4) (hk : k ≤ (Demand.other 10).length) :
    RowCuts r f b c q v rem a k := by
  change k ≤ 9 at hk
  have K := table ⟨r-5,by omega⟩ ⟨a,by omega⟩ ⟨k,by omega⟩
  simp only [Nat.sub_add_cancel rp] at K
  apply K.trans
  unfold minimumLoad
  split
  · have T := clipped_area_bound ((f-6)::b::c::q::rem) (by decide : 0 < 6)
      (by assumption : a+k ≤ 6)
      (by intro i hi;simp only [List.mem_cons] at hi;rcases hi with rfl|rfl|rfl|rfl|h <;>
            first | omega | exact (cap i h).trans vu)
      (by simp only [List.sum_cons];omega : 43+r ≤ ((f-6)::b::c::q::rem).sum)
    simp only [List.map_cons,List.sum_cons] at T
    omega
  · have eq : rem.map (min (a+k)) = rem := by
      conv_rhs => rw [←List.map_id rem]
      exact List.map_congr_left (fun i hi => min_eq_right ((cap i hi).trans (by omega)))
    rw [eq]
    omega

theorem six_rows {μ : YoungDiagram} {r : ℕ} (rp : 5 ≤ r) (ru : r ≤ 17)
    (area : μ.card = 55+2*r) (six : 6 ≤ μ.rowLen 0) (fu : μ.rowLen 0 ≤ 12)
    (bu : μ.rowLen 1 ≤ 6) : Rows μ r := by
  have height : 5 ≤ μ.colLen 0 := by
    by_contra! h
    have H := rowPrefix_eq_card μ (by omega : μ.colLen 0 ≤ 4)
    have A := prefix_weight_antitone μ 1 4 (by decide)
    have W : rowPrefix μ 1 = μ.rowLen 0 := by simp [rowPrefix]
    omega
  obtain ⟨f,b,c,q,v,l,rows⟩ := ColumnLR.first_five_of_length μ.rowLens
    (by rwa [length_rowLens])
  have head : μ.rowLen 0 = f ∧ μ.rowLen 1 = b := by
    have len : 2 ≤ μ.rowLens.length := by rw [length_rowLens];omega
    have A := μ.get_rowLens (i:=0) (h:=by omega)
    have B := μ.get_rowLens (i:=1) (h:=by omega)
    rw [←A,←B]
    simp [rows]
  have pos := μ.pos_of_mem_rowLens v (by rw [rows];simp)
  have ord := μ.rowLens_sorted.pairwise
  rw [rows] at ord
  have tail := (List.pairwise_cons.mp ord.of_cons).1
  have cu : c ≤ b := tail _ (by simp)
  have qu : q ≤ b := tail _ (by simp)
  have vu : v ≤ b := tail _ (by simp)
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
    cuts _ rp ru (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) bound⟩

#print axioms six_rows
end
end KiwiLean.S0047.TenWide
