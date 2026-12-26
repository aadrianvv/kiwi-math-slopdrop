import KiwiLean.S0047.FiniteNearRow

namespace KiwiLean.S0047.FiniteCore.Slim27.Twist
noncomputable section
open YoungDiagram Finset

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



#print axioms subset_exact_cut_bound
end
end KiwiLean.S0047.FiniteCore.Slim27.Twist
