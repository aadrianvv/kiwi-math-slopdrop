import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace KiwiLean.Wave56_7

theorem westSumFlatMap {α M : Type*} [AddMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]

end KiwiLean.Wave56_7
