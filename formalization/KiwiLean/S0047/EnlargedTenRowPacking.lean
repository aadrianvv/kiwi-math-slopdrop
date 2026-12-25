import KiwiLean.S0047.EnlargedTenSixRows
import KiwiLean.S0047.EnlargedMediumPack

/-! Integral packing of the index-ten row cuts. The option with no index
is the parity row and receives only unmarked colours. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked ShortTail Greedy Finset TwelveResidual

def packedRows (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (f b c q v : ℕ) (l ys : List ℕ),
    μ.rowLens = f::b::c::q::v::l ∧ 6 ≤ f ∧ 0 < v ∧
    Fits ys (l.map (min 4)) ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ j, 0 < j → ys.count j%2=0) ∧
    let w := (f-6)::b::c::q::remain l ys
    let A := Demand.marked 10 r
    let B := Demand.other 10
    ∃ U : Option (Fin w.length) → Finset (Fin A.length),
    ∃ V : Option (Fin w.length) → Finset (Fin B.length),
      (∀ i, (univ.filter (fun j => i ∈ U j)).card = A.get i) ∧
      (∀ i, (univ.filter (fun j => i ∈ V j)).card = B.get i) ∧
      U none = ∅ ∧ (∀ j, (U j).card + (V j).card = j.elim (v-r%2) w.get)

private theorem list_get (xs : List ℕ) (f : ℕ → ℕ) :
    (∑ j, f (xs.get j)) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map xs f)

set_option maxHeartbeats 500000 in
theorem pack_row_cuts {μ : YoungDiagram} {r f b c q v : ℕ} {l ys : List ℕ}
    (size : μ.card = 55+2*r) (rows : μ.rowLens = f::b::c::q::v::l)
    (hf : 6 ≤ f) (hv : 0 < v) (F : Fits ys (l.map (min 4))) (M : ys.sum = r)
    (K : ∀ a k, a ≤ 4 → k ≤ (Demand.other 10).length →
      RowCuts r f b c q v (remain l ys) a k) :
    let w := (f-6)::b::c::q::remain l ys
    let A := Demand.marked 10 r
    let B := Demand.other 10
    ∃ U : Option (Fin w.length) → Finset (Fin A.length),
    ∃ V : Option (Fin w.length) → Finset (Fin B.length),
      (∀ i, (univ.filter (fun j => i ∈ U j)).card = A.get i) ∧
      (∀ i, (univ.filter (fun j => i ∈ V j)).card = B.get i) ∧
      U none = ∅ ∧ (∀ j, (U j).card + (V j).card = j.elim (v-r%2) w.get) := by
  let w := (f-6)::b::c::q::remain l ys
  let A := Demand.marked 10 r
  let B := Demand.other 10
  let z : Option (Fin w.length) → ℕ := fun j => j.elim (v-r%2) w.get
  let g : Option (Fin w.length) → ℕ := fun j => j.elim 0 (fun _ => 4)
  have ord := μ.rowLens_sorted.pairwise
  rw [rows] at ord
  have cap : ∀ i ∈ l, i ≤ v := (List.pairwise_cons.mp ord.of_cons.of_cons.of_cons.of_cons).1
  have rem := (remain_data F v cap).1
  have area := μ.sum_rowLens_eq_card
  rw [rows,size] at area
  have mass : (∑ i, A.get i) + (∑ i, B.get i) = ∑ j, z j := by
    rw [Demand.sum_get,Demand.sum_get,Fintype.sum_option]
    change (Demand.marked 10 r).sum + 30 = v-r%2 + ∑ j, id (w.get j)
    rw [Demand.marked,Demand.four_sum,list_get,List.map_id]
    simp only [w,List.sum_cons] at area ⊢
    omega
  have rank (T : Finset (Fin A.length)) (Q : Finset (Fin B.length)) :
      (∑ i ∈ T, A.get i) + (∑ i ∈ Q, B.get i) ≤
      ∑ j, min (z j) (min (g j) T.card + Q.card) := by
    have pa : T.card ≤ 4 := T.card_le_univ.trans (by simp [A,Demand.marked,Demand.four])
    have qb : Q.card ≤ B.length := by simpa using Q.card_le_univ
    have C := K T.card Q.card pa qb
    have D := Nat.add_le_add (sum_bound A A T)
      (sum_bound B [8,4,3,3,3,3,2,2,2] Q)
    refine D.trans (C.trans_eq ?_)
    rw [Fintype.sum_option]
    change _ = min (v-r%2) (min 0 T.card+Q.card) +
      ∑ j, min (w.get j) (min 4 T.card+Q.card)
    rw [min_eq_right pa,list_get w (fun x => min x (T.card+Q.card))]
    simp only [w,List.map_cons,List.sum_cons,Nat.zero_min,Nat.zero_add]
    rw [show (fun x => min x (T.card+Q.card)) = min (T.card+Q.card) from
      funext (fun x => min_comm _ _)]
    rw [min_comm (v-r%2) Q.card,min_comm (f-6) (T.card+Q.card),min_comm b (T.card+Q.card),
      min_comm c (T.card+Q.card),min_comm q (T.card+Q.card)]
    ac_rfl
  obtain ⟨V,W,H₁,H₂,G,E⟩ := NarrowGate.fill_gates A.get B.get z g mass rank
  exact ⟨V,W,H₁,H₂,Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (G none)),E⟩

theorem pack_rows {μ : YoungDiagram} {r : ℕ} (size : μ.card = 55+2*r)
    (H : Rows μ r) : packedRows μ r := by
  obtain ⟨f,b,c,q,v,l,ys,rows,hf,hv,F,M,U,P,K⟩ := H
  refine ⟨f,b,c,q,v,l,ys,rows,hf,hv,F,M,U,P,?_⟩
  exact pack_row_cuts size rows hf hv F M K

#print axioms pack_rows
end
end KiwiLean.S0047.TenWide
