import KiwiLean.S0047.EnlargedTwistedIntermediateDemand
import KiwiLean.S0047.EnlargedTwistedIntermediateTail
namespace KiwiLean.S0047.ShortTail
open OAI.Saxl

/-! Fully constructive reduction: use explicit descending insertion.
The bound is valid for any threshold, so no correctness axiom about sorting enters. -/
def insertHigh (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::ys => if y≤x then x::y::ys else y::insertHigh x ys

def sortHigh : List ℕ → List ℕ
  | [] => []
  | x::xs => insertHigh x (sortHigh xs)

def exactCutThreshold (ds : List ℕ) (k : ℕ) : ℕ :=
  (sortHigh ds).getD (k-1) 0

def exactCutBound (ds : List ℕ) (k : ℕ) : ℕ :=
  let b := exactCutThreshold ds k
  b*k + (ds.map (· - b)).sum

open Finset
open scoped BigOperators

lemma subset_exact_cut_bound (ds : List ℕ) (P : Finset (Fin ds.length)) :
    (∑ i∈P, ds.get i) ≤ exactCutBound ds P.card := by
  let b := exactCutThreshold ds P.card
  have H : (∑ i∈P, ds.get i) ≤ ∑ i∈P, (b+(ds.get i-b)) :=
    Finset.sum_le_sum (fun i _ => by omega)
  rw [Finset.sum_add_distrib] at H
  have L : (∑ i∈P, (ds.get i-b)) ≤ ∑ i:Fin ds.length, (ds.get i-b) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have E : (∑ i:Fin ds.length, (ds.get i-b))=(ds.map (·-b)).sum := by
    rw [←List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map ds (·-b))
  have H' : (∑ i∈P, ds.get i) ≤ P.card*b+(∑ i∈P,(ds.get i-b)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using H
  calc
    _ ≤ P.card*b+(∑ i∈P,(ds.get i-b)) := H'
    _ ≤ P.card*b+(ds.map (·-b)).sum := Nat.add_le_add_left (L.trans_eq E) _
    _ = exactCutBound ds P.card := by
      unfold exactCutBound
      change P.card*b+(ds.map (·-b)).sum = b*P.card+(ds.map (·-b)).sum
      rw [Nat.mul_comm P.card b]


def radiusLimit (m : ℕ) : ℕ := if m % 2 = 1 then (m-1)/2 else 3*m/2+2

def smallCutCheck (m r q t a : ℕ) : Bool :=
  decide (q*(exactCutBound (Demand.marked m r) a +
    exactCutBound (Demand.other m) (t-a)+a) <
    t*(triangle m+r-2*m-3-r%2) + q*(3*t+min t (q-7)) + q)

def indexCutCheck (m : ℕ) : Bool :=
  (List.range (radiusLimit m+1)).all fun r =>
    if r = 0 then true else
    (List.range ((2*m+3)/4+1)).all fun q =>
      if q = 0 then true else
      (List.range (q+1)).all fun t =>
        if t = 0 then true else
        (List.range (min t 4+1)).all fun a =>
          if t-a ≤ (Demand.other m).length then smallCutCheck m r q t a else true

example : exactCutBound (Demand.marked 13 1) 0 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem intermediate_cut_certificate {m : ℕ} (hm : ColumnLR.IntermediateIndex m) :
    indexCutCheck m = true := by
  unfold ColumnLR.IntermediateIndex at hm
  rcases hm with h|h|h|h|h|h|h|h <;> subst m <;> decide +kernel

theorem intermediate_small_cut_numeric {m r q t a:ℕ}
    (hm:ColumnLR.IntermediateIndex m) (odd:m%2=1→2*r<m+1)
    (even:m%2=0→2*r<3*m+6) (rp:0<r) (qp:0<q) (tp:0<t)
    (qmax:q≤(2*m+3)/4) (tq:t≤q) (at_le:a≤t) (a4:a≤4)
    (bl:t-a≤(Demand.other m).length) :
    q*(exactCutBound (Demand.marked m r) a +
      exactCutBound (Demand.other m) (t-a)+a) <
    t*(triangle m+r-2*m-3-r%2) + q*(3*t+min t (q-7)) + q := by
  have rad:r≤radiusLimit m:=by unfold radiusLimit;split <;> omega
  have H:=List.all_eq_true.mp (intermediate_cut_certificate hm) r (List.mem_range.mpr (by omega))
  simp only [ite_eq_right rp.ne'] at H
  have K:=List.all_eq_true.mp H q (List.mem_range.mpr (by omega))
  simp only [ite_eq_right qp.ne'] at K
  have L:=List.all_eq_true.mp K t (List.mem_range.mpr (by omega))
  simp only [ite_eq_right tp.ne'] at L
  have A:=List.all_eq_true.mp L a (List.mem_range.mpr (by omega))
  simpa only [ite_eq_left bl,smallCutCheck,decide_eq_true_eq] using A

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem midrange_cut_certificate {m : ℕ} (hm : MidIndex m) :
    indexCutCheck m = true := by
  by_cases H:ColumnLR.IntermediateIndex m
  · exact intermediate_cut_certificate H
  · have h:m=10∨m=11∨m=12∨m=14:=by
      unfold ColumnLR.IntermediateIndex at H
      obtain ⟨lo,hi⟩:=hm
      omega
    rcases h with h|h|h|h <;> subst m <;> decide +kernel

theorem midrange_small_cut_numeric {m r q t a:ℕ}
    (hm:MidIndex m) (odd:m%2=1→2*r<m+1)
    (even:m%2=0→2*r<3*m+6) (rp:0<r) (qp:0<q) (tp:0<t)
    (qmax:q≤(2*m+3)/4) (tq:t≤q) (at_le:a≤t) (a4:a≤4)
    (bl:t-a≤(Demand.other m).length) :
    q*(exactCutBound (Demand.marked m r) a +
      exactCutBound (Demand.other m) (t-a)+a) <
    t*(triangle m+r-2*m-3-r%2) + q*(3*t+min t (q-7)) + q := by
  have rad:r≤radiusLimit m:=by unfold radiusLimit;split <;> omega
  have H:=List.all_eq_true.mp (midrange_cut_certificate hm) r (List.mem_range.mpr (by omega))
  simp only [ite_eq_right rp.ne'] at H
  have K:=List.all_eq_true.mp H q (List.mem_range.mpr (by omega))
  simp only [ite_eq_right qp.ne'] at K
  have L:=List.all_eq_true.mp K t (List.mem_range.mpr (by omega))
  simp only [ite_eq_right tp.ne'] at L
  have A:=List.all_eq_true.mp L a (List.mem_range.mpr (by omega))
  simpa only [ite_eq_left bl,smallCutCheck,decide_eq_true_eq] using A

#print axioms midrange_cut_certificate
#print axioms intermediate_cut_certificate
#print axioms intermediate_small_cut_numeric
end KiwiLean.S0047.ShortTail
