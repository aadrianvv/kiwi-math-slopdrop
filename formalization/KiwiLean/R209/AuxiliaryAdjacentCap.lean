import KiwiLean.R209.AuxiliaryExistence
import KiwiLean.R209.AdjacentBatch
import Mathlib.Data.List.Pairwise

/-!
# R209: hand off auxiliary existence to the genuine adjacent cap

The witness forbidden by suffix counting is the canonical ordered pair
of its position sets. A long enough actual matching list gives precisely
those position sets by keeping its first h pairs.
-/

namespace KiwiLean.R209

/-- A finite good word meets the original strict adjacent matching cap
for any observation function that reports its letters in range. -/
theorem auxGood_adjacentCap_of_observe {p q n : ℕ} {word : AuxWord q n}
    (good : AuxGood p word) (observe : ℕ → Option (Fin q))
    (observed : ∀ position : Fin n, observe position.val = some (word position)) :
    AdjacentMatchingCap observe n 1 (p ^ 2) := by
  classical
  intro a b c ab bc cn pairs ordered valid
  rw [Nat.mul_one]
  by_contra! long
  let m := c - a
  let h := auxWitnessSize p m
  have mpos : 0 < m := by dsimp [m]; omega
  have fits : a + m ≤ n := by dsimp [m]; omega
  have enoughPairs : h ≤ pairs.length := auxWitnessSize_le_of_mul_ge mpos long
  let getIndex (j : Fin h) : Fin pairs.length := ⟨j.val, j.isLt.trans_le enoughPairs⟩
  let pair (j : Fin h) := pairs.get (getIndex j)
  have ranges (j : Fin h) :
      a ≤ (pair j).1 ∧ (pair j).1 < b ∧ b ≤ (pair j).2 ∧ (pair j).2 < c ∧
        observe (pair j).1 = observe (pair j).2 :=
    valid (pair j) (List.get_mem _ _)
  let leftAt (j : Fin h) : Fin m := ⟨(pair j).1 - a, by have := ranges j; dsimp [m]; omega⟩
  let rightAt (j : Fin h) : Fin m := ⟨(pair j).2 - a, by have := ranges j; dsimp [m]; omega⟩
  have advances {u v : Fin h} (lt : u < v) : (pair u).1 < (pair v).1 ∧ (pair u).2 < (pair v).2 :=
    (show pairs.Pairwise _ from ordered).rel_get_of_lt (show getIndex u < getIndex v from lt)
  have leftMono : StrictMono leftAt := by
    intro u v uv
    have lu := (ranges u).1
    have lv := (ranges v).1
    have step := (advances uv).1
    change (pair u).1 - a < (pair v).1 - a
    omega
  have rightMono : StrictMono rightAt := by
    intro u v uv
    have ru := (ranges u).2.2.1
    have rv := (ranges v).2.2.1
    have step := (advances uv).2
    change (pair u).2 - a < (pair v).2 - a
    omega
  let cut : Fin m := ⟨b - a, by dsimp [m]; omega⟩
  let L := Finset.univ.image leftAt
  let R := Finset.univ.image rightAt
  have ls : L.card = h := by simp [L, Finset.card_image_of_injective _ leftMono.injective]
  have rs : R.card = h := by simp [R, Finset.card_image_of_injective _ rightMono.injective]
  have leftMem (j : Fin h) : leftAt j ∈ L := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have rightMem (j : Fin h) : rightAt j ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have leftSorted := Finset.orderEmbOfFin_unique ls leftMem leftMono
  have rightSorted := Finset.orderEmbOfFin_unique rs rightMem rightMono
  have witness : (cut, L, R) ∈ auxCutWitnesses m h := by
    apply mem_auxCutWitnesses.2
    refine ⟨ls, rs, by change 0 < b - a; omega, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
      have := ranges j
      change (pair j).1 - a < b - a
      omega
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
      have := ranges j
      change b - a ≤ (pair j).2 - a
      omega
  have agrees : auxOrderMatched (auxSlice word a m fits) L R h := by
    refine ⟨ls, rs, fun k => ?_⟩
    rw [← leftSorted, ← rightSorted]
    have range := ranges k
    let ig : Fin n := ⟨(pair k).1, by omega⟩
    let jg : Fin n := ⟨(pair k).2, by omega⟩
    have same : word ig = word jg := Option.some.inj (by
      rw [← observed, ← observed]
      exact range.2.2.2.2)
    have liftLeft : auxSlice word a m fits (leftAt k) = word ig := by
      apply congrArg word
      exact Fin.ext (by change a + ((pair k).1 - a) = (pair k).1; omega)
    have liftRight : auxSlice word a m fits (rightAt k) = word jg := by
      apply congrArg word
      exact Fin.ext (by change a + ((pair k).2 - a) = (pair k).2; omega)
    exact liftLeft.trans (same.trans liftRight.symm)
  exact good a m fits (mem_auxBadCellWords.2 ⟨(cut, L, R), witness, agrees⟩)

/-- All-length finite existence over the original auxiliary alphabet,
with the checked strict adjacent cap ready for the §2 weak conversion. -/
theorem exists_auxiliary_word_adjacent {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    ∃ word : AuxWord (p ^ 32) n, ∀ observe : ℕ → Option (Fin (p ^ 32)),
      (∀ i : Fin n, observe i.val = some (word i)) → AdjacentMatchingCap observe n 1 (p ^ 2) := by
  obtain ⟨word, good⟩ := exists_auxGood_word hp n
  exact ⟨word, auxGood_adjacentCap_of_observe good⟩

end KiwiLean.R209
