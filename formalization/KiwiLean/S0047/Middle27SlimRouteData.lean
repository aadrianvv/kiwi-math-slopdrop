import KiwiLean.S0047.RimRows

namespace KiwiLean.S0047.FiniteCore.Slim27
noncomputable section

def patternFits (w v : List ℕ) : Prop :=
  (∀ i ∈ List.range w.sum, readRow v (i+1) + w.countP (fun n => decide (i < n)) ≤
    readRow v i + w.countP (fun n => decide (i+1 < n))) ∧
  w.countP (fun n => decide (0 < n)) + 2 ≤ readRow v 0 ∧
  (w.countP (fun n => decide (2 < n)) < readRow v 2 ∨
    w.countP (fun n => decide (1 < n)) + 3 ≤ readRow v 1)

instance (w v : List ℕ) : Decidable (patternFits w v) := by
  unfold patternFits
  infer_instance


def routeTable27 : List (List ℕ) := [
  [6,6],
  [4,3,3],
  [4,4,3],
  [6,3,3],
  [6,4,2],
  [6,5,1],
  [1,1,1,1],
  [2,2,2,2],
  [3,2,2,1],
  [3,3,1,1],
  [3,3,2,2],
  [3,3,3,1],
  [4,3,2,1],
  [4,4,1,1],
  [3,3,3,2],
  [4,3,2,2],
  [4,4,2,1],
  [3,3,3,3],
  [4,4,2,2],
  [5,3,2,2],
  [5,3,3,1],
  [5,4,2,1],
  [5,5,1,1],
  [6,2,2,2],
  [6,3,2,1],
  [6,4,1,1],
  [2,2,2,1,1],
  [3,2,1,1,1],
  [4,2,2,1,1],
  [4,3,1,1,1],
  [4,2,2,2,1],
  [5,2,2,2,1],
  [5,3,2,1,1],
  [5,4,1,1,1],
  [6,2,2,1,1],
  [6,3,1,1,1],
  [5,2,2,1,1,1]]


end
end KiwiLean.S0047.FiniteCore.Slim27
