import KiwiLean.S0047.EnlargedTwistedIntermediateSlimActual
import KiwiLean.S0047.EnlargedTwistedLowActual

/-! Exact colour-count-dependent upper bounds, independent of target shape.
The finite certificate only examines source index, radius and cut cardinalities. -/
namespace KiwiLean.S0047.ShortTail
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

def cutThreshold (ds : List ℕ) (k : ℕ) : ℕ :=
  (ds.mergeSort (· ≥ ·)).getD (k-1) 0

def cutDemandBound (ds : List ℕ) (k : ℕ) : ℕ :=
  let b := cutThreshold ds k
  b*k + (ds.map (· - b)).sum

lemma subset_demand_bound (ds : List ℕ) (P : Finset (Fin ds.length)) :
    (∑ i∈P, ds.get i) ≤ cutDemandBound ds P.card := by
  let b := cutThreshold ds P.card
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
    _ = cutDemandBound ds P.card := by
      unfold cutDemandBound
      change P.card*b+(ds.map (·-b)).sum = b*P.card+(ds.map (·-b)).sum
      rw [Nat.mul_comm P.card b]

end
end KiwiLean.S0047.ShortTail
