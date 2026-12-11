import KiwiLean.WestDiagonal.WestTallyBlocks

namespace KiwiLean.Wave56_7

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem westSumUniformBound (l : List Nat) (m : Nat) (h : ∀ a∈l,a≤m) :
    l.sum ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    have H := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have J := h a List.mem_cons_self
    omega

theorem westProfileLeaves_length (ord : List Nat) (g : Array (Option Nat)) (n : Nat) :
    (profileLeaves ord g n).length≤4^n := by
  induction n generalizing g with
  | zero => simp [profileLeaves]
  | succ n ih =>
    rw [profileLeaves]
    cases h : profileBad ord g with
    | ok b => cases b <;> simp [Nat.one_le_pow]
    | error i =>
      rw [List.length_flatMap,pow_succ,Nat.mul_comm]
      have H := westSumUniformBound ((List.range 4).map
        (fun j => (profileLeaves ord (g.set! i (some j)) n).length)) (4^n) (by
          intro a ha
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
          exact ih _)
      simpa using H

theorem allProfileLeaves_length_upper : allProfileLeaves.length<tallyRadix := by
  unfold allProfileLeaves
  rw [List.length_flatMap]
  have H := westSumUniformBound (markerWords.map (fun ord =>
    (profileLeaves ord (Array.replicate 9 none) 10).length)) (4^10) (by
      intro a ha
      obtain ⟨o,_,rfl⟩ := List.mem_map.mp ha
      exact westProfileLeaves_length _ _ _)
  have L : markerWords.length=40320 := by
    unfold markerWords
    rw [← (List.permutations_perm_permutations' _).length_eq,List.length_permutations]
    decide
  simp only [List.length_map,L] at H
  exact lt_of_le_of_lt H (by decide)

theorem tallyPack_flatMap (l : List α) (F : α → List Nat) :
    tallyPack B (l.flatMap F) = (l.map (fun a => tallyPack B (F a))).sum := by
  unfold tallyPack
  rw [List.map_flatMap,westSumFlatMap]

theorem tallyPack_profile :
    tallyPack tallyRadix (allProfileLeaves.map tallyId) =
      (tallyPrefixes.map fastTallyPrefix).sum := by
  let F := fun o => (fastProfileLeaves (programBad o) (Array.replicate 9 none) 10).map (profileWeight o)
  have P : ((tallyPrefixes.flatMap tallyPrefixWords).flatMap F).Perm fastAllProfileWeights :=
    tallyPrefixWords_partition.flatMap_right F
  have E := ((P.map tallyId).map (fun i => tallyRadix^i)).sum_eq
  change tallyPack tallyRadix (((tallyPrefixes.flatMap tallyPrefixWords).flatMap F).map tallyId) =
    tallyPack tallyRadix (fastAllProfileWeights.map tallyId) at E
  calc
    _ = tallyPack tallyRadix (fastAllProfileWeights.map tallyId) :=
      congrArg (fun l : List ProfileWeight => tallyPack tallyRadix (l.map tallyId)) fastAllProfileWeights_eq.symm
    _ = _ := E.symm
    _ = _ := by
      rw [List.flatMap_assoc,List.map_flatMap,tallyPack_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      unfold fastTallyPrefix
      rw [List.map_flatMap]
      simp only [F,List.map_map,Function.comp_def]

def tallyExpectedIds : List Nat :=
  (List.range tallyFrequencies.length).flatMap (fun i => List.replicate (tallyFrequencies[i]?.getD 0) i)

theorem tallyExpectedIds_lt {i : Nat} (h : i∈tallyExpectedIds) : i<tallyKeys.length := by
  unfold tallyExpectedIds at h
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
  exact (show tallyFrequencies.length = tallyKeys.length by decide) ▸ List.mem_range.mp hj

theorem tallyExpectedIds_length : tallyExpectedIds.length<tallyRadix := by
  rw [tallyExpectedIds,List.length_flatMap]
  decide +kernel

theorem tallyPack_counts_generic (B : Nat) (fs : List Nat) :
    tallyPack B ((List.range fs.length).flatMap (fun i => List.replicate (fs[i]?.getD 0) i)) =
    Nat.ofDigits B fs := by
  rw [tallyPack_flatMap,Nat.ofDigits_eq_sum_mapIdx]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    have H : j<fs.length := by simpa using h₁
    simp [tallyPack,List.map_replicate,List.getElem?_eq_getElem H]

theorem tallyPack_expected :
    tallyPack tallyRadix tallyExpectedIds = Nat.ofDigits tallyRadix tallyFrequencies :=
  tallyPack_counts_generic _ _


def tallyReadKey (i : Nat) : ProfileWeight := tallyKeys[i]?.getD (0,0,0,0,0,0)

theorem allProfileLeaves_tally (h : (tallyPrefixes.map fastTallyPrefix).sum =
    Nat.ofDigits tallyRadix tallyFrequencies) :
    allProfileLeaves.Perm (tallyExpectedIds.map tallyReadKey) := by
  have E : (allProfileLeaves.map tallyId).Perm tallyExpectedIds := by
    apply tallyPack_length_bound tallyRadix (tallyKeys.length+1) (by decide)
    · simpa using allProfileLeaves_length_upper
    · exact tallyExpectedIds_length
    · intro a ha
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
      exact Nat.lt_succ_of_le List.idxOf_le_length
    · intro a ha
      exact Nat.lt_succ_of_lt (tallyExpectedIds_lt ha)
    · rw [tallyPack_profile,tallyPack_expected,h]
  have R := E.map tallyReadKey
  rw [List.map_map] at R
  have EM : allProfileLeaves.map (tallyReadKey ∘ tallyId) = allProfileLeaves.map id := by
    apply List.map_congr_left
    intro w hw
    change tallyReadKey (tallyId w) = w
    have H := tallyExpectedIds_lt (E.mem_iff.mp (List.mem_map.mpr ⟨w,hw,rfl⟩))
    have J := List.idxOf_lt_length_iff.mp H
    exact congrArg (fun o : Option ProfileWeight => o.getD (0,0,0,0,0,0))
      (List.getElem?_idxOf J)
  have EN := EM.trans (List.map_id _)
  exact (List.Perm.of_eq EN.symm).trans R

#print axioms allProfileLeaves_tally
end KiwiLean.Wave56_7
