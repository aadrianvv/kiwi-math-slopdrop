import KiwiLean.Wave33_1

/-! The strict recurrence comparison at twelve. Only the three larger right-hand-side
unrestricted permutation counts in the final theorem use external replay. -/
namespace KiwiLean.Wave12_2
open KiwiLean.Wave33_1

private def fixedWords (n : ℕ) : List (List ℕ) :=
  (List.range n).permutations'.filter fun p => theta (theta p) == p

/-- Count every permutation on 0,...,n-1 fixed by two applications of θ. -/
def fixedCount (n : ℕ) : ℕ := (fixedWords n).length

private def atoms : List (List ℕ) :=
  [[0], [1,0], [2,3,1,0], [2,5,10,8,6,9,3,11,7,4,1,0], [3,0,2,1],
   [5,2,6,8,3,7,4,1,0], [8,0,5,7,1,2,6,4,3], [11,0,2,10,1,5,9,4,6,3,8,7]]

-- Entry k of the table contains direct sums of total length k.
private def table : ℕ → List (List (List ℕ))
  | 0 => [[[]]]
  | n+1 =>
    let prev := table n
    prev ++ [atoms.flatMap fun a =>
      if a.length ≤ n+1 then
        let k := n+1-a.length
        (prev[k]?.getD []).map fun p => a ++ p.map (a.length+·)
      else []]

private def witnesses := ((table 12)[12]?).getD []

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem size_check : witnesses.length = 937 := by decide +kernel
-- Distinct sorted base-13 codes certify distinct words with adjacent comparisons.
private def codes := witnesses.map fun p => p.foldl (fun acc x => 13*acc+x) 0

private theorem distinct_check : witnesses.Nodup := by
  have h : codes.IsChain (· < ·) := by decide +kernel
  exact List.Nodup.of_map _ (h.pairwise.imp fun hlt => ne_of_lt hlt)

private theorem word_check : witnesses.all (fun p =>
    decide (p.Perm (List.range 12)) && (theta (theta p) == p)) = true := by
  decide +kernel

theorem lower_bound_twelve : 937 ≤ fixedCount 12 := by
  have sub : witnesses ⊆ fixedWords 12 := by
    intro p hp
    have h := List.all_eq_true.mp word_check p hp
    simpa [fixedWords, List.mem_permutations'] using h
  simpa only [fixedCount, size_check] using (List.subperm_of_subset distinct_check sub).length_le

theorem recurrence_strict_at_twelve (h₁₁ : fixedCount 11 = 502)
    (h₁₀ : fixedCount 10 = 271) (h₈ : fixedCount 8 = 78) :
    fixedCount 11 + fixedCount 10 + 2 * fixedCount 8 + 2 * fixedCount 3 < fixedCount 12 := by
  have h₃ : fixedCount 3 = 3 := by decide +kernel
  rw [h₁₁, h₁₀, h₈, h₃]
  exact lt_of_lt_of_le (by decide : 502 + 271 + 2*78 + 2*3 < 937) lower_bound_twelve

#print axioms lower_bound_twelve
#print axioms recurrence_strict_at_twelve
end KiwiLean.Wave12_2
