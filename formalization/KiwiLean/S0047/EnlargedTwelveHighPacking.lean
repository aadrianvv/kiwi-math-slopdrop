import KiwiLean.S0047.EnlargedTwelveFreeColumns
import KiwiLean.S0047.EnlargedMediumPack

/-! Integral versions of the two uniform Hall bounds. The row case
forbids marked colours in the parity row. The column case saturates
each positive short load, leaving exactly the prescribed budget. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl Adaptive Marked ShortTail Greedy Finset

def packedColumns (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (k a b B : ℕ) (pre raw ys : List ℕ),
    let xs := skipColumn raw (paritySkip r)
    let top := (a-3)::(b-2)::pre
    let L := (top++xs).zip (List.replicate top.length 0++ys)
    let ds := Demand.palette 12 k r
    8 ≤ k ∧ k ≤ 10 ∧ 3 ≤ a ∧ 2 ≤ b ∧
    a::b::(pre++raw) = μ.transpose.rowLens ∧
    B+5+deleted r raw = (staircase k).card+r%2 ∧ r%2 ≤ deleted r raw ∧
    Fits ys (xs.map (min 4)) ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ i, 0 < i → ys.count i%2=0) ∧
    ∃ V : Fin L.length → Finset (Fin ds.length),
      (∀ i, (univ.filter (fun j => i ∈ V j)).card = ds.get i) ∧
      (∀ j, (V j).card ≤ residual L j) ∧
      (∀ j ∈ occupied L, (V j).card = residual L j) ∧
      (∑ j, (residual L j - (V j).card)) = B

theorem pack_columns {μ : YoungDiagram} {r : ℕ} (H : FreeColumns μ r) :
    packedColumns μ r := by
  obtain ⟨k,a,b,B,pre,raw,ys,kl,ku,A,C,rows,budget,pos,F,M,U,P,dummy,total,cuts⟩ := H
  refine ⟨k,a,b,B,pre,raw,ys,kl,ku,A,C,rows,budget,pos,F,M,U,P,?_⟩
  exact Medium.pack_lists (Demand.palette 12 k r).get ((a-3)::(b-2)::pre)
    (skipColumn raw (paritySkip r)) ys dummy (by rw [Demand.sum_get];exact total) cuts

def packedRows (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (f b c q v : ℕ) (l ys : List ℕ),
    μ.rowLens = f::b::c::q::v::l ∧ 6 ≤ f ∧ 0 < v ∧
    Fits ys (l.map (min 4)) ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ j, 0 < j → ys.count j%2=0) ∧
    let w := (f-6)::b::c::q::remain l ys
    let A := Demand.marked 12 r
    let B := Demand.other 12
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
theorem pack_rows {μ : YoungDiagram} {r : ℕ} (size : μ.card = 78+2*r)
    (H : FiveRows μ r) : packedRows μ r := by
  obtain ⟨f,b,c,q,v,l,ys,rows,hf,hv,F,M,U,P,K⟩ := H
  refine ⟨f,b,c,q,v,l,ys,rows,hf,hv,F,M,U,P,?_⟩
  let w := (f-6)::b::c::q::remain l ys
  let A := Demand.marked 12 r
  let B := Demand.other 12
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
    change (Demand.marked 12 r).sum + 49 = v-r%2 + ∑ j, id (w.get j)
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
      (sum_bound B [10,5,4,4,4,4,3,3,3,3,2,2,2] Q)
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

#print axioms pack_columns
#print axioms pack_rows
end
end KiwiLean.S0047.TwelveResidual
