import KiwiLean.S0047.FiniteThirdBlocks

/-! Taking a point stabilizer inside the left block of the
two-letter test gives the mean over a transposition subgroup
inside the last three letters. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Equiv Equiv.Perm Finset
noncomputable section

lemma nested_pair {n : ℕ} (F : classFunctions (n+3)) (g : PermN n) (b : PermN 2) :
    F.val (pairBlock (n+1) (oneBlock n g,b)) =
    F.val (thirdBlock n (g,finSumPerm (1 : PermN 1) b)) := by
  have E : IsConj (pairBlock (n+1) (oneBlock n g,b))
      (thirdBlock n (g,finSumPerm (1 : PermN 1) b)) := by
    apply partition_eq_of_isConj.mpr
    apply Nat.Partition.ext
    have B : oneBlock n g =
        (finCongr (show n+1=n+1 from rfl)).permCongr (finSumPerm g (1 : PermN 1)) := rfl
    rw [pairBlock,thirdBlock,block_spec,block_spec,B]
    simp only [parts_partition_permCongr,parts_partition_finSumPerm,add_assoc]
    exact congrArg (g.partition.parts + ·) (parts_partition_finSumPerm (1 : PermN 1) b).symm
  obtain ⟨k,e⟩ := isConj_iff.mp E
  rw [←e,class_conj]

lemma pair_as_third {n : ℕ} (F : classFunctions (n+3)) (g : PermN n) :
    F.val (pairBlock (n+1) (oneBlock n g,pairSwap)) =
      F.val (thirdBlock n (g,thirdSwap)) := by
  let c := thirdCycle
  have B : finSumPerm (1 : PermN 1) pairSwap = c * thirdSwap * c⁻¹ := by decide
  rw [nested_pair,B,third_conj]

lemma block_as_third {n : ℕ} (F : classFunctions (n+3)) (g : PermN n) :
    F.val (pairBlock (n+1) (oneBlock n g,1)) =
      F.val (thirdBlock n (g,1)) := by
  rw [nested_pair,finSumPerm_one]

def markedThird {n : ℕ} (F : classFunctions (n+3)) : classFunctions n := by
  refine ⟨fun g => (2:ℂ)⁻¹*(F.val (thirdBlock n (g,1)) + F.val (thirdBlock n (g,thirdSwap))),?_⟩
  intro g h eq
  obtain ⟨k,rfl⟩ := isConj_iff.mp (isConj_of_permPartition_eq eq)
  have H (b : PermN 3) : F.val (thirdBlock n (k*g*k⁻¹,b)) = F.val (thirdBlock n (g,b)) := by
    have E : (k*g*k⁻¹,b) = (k,(1 : PermN 3))*(g,b)*(k,1)⁻¹ := by simp
    rw [E,map_mul,map_mul,map_inv,class_conj]
  simp only [H]

theorem marked_character {n : ℕ} (q : Nat.Partition (n+3)) (g : PermN n) :
    (markedThird (spechtCharacter q)).val g =
      (meanClass (n:=n+1) (partitionTableau q)).val (oneBlock n g) := by
  change (2:ℂ)⁻¹ * (_ + _) = (2:ℂ)⁻¹ *
    ((spechtCharacter q).val (pairBlock (n+1) (oneBlock n g,1)) +
      (spechtCharacter q).val (pairBlock (n+1) (oneBlock n g,pairSwap)))
  rw [block_as_third,pair_as_third]

#print axioms marked_character
end
end KiwiLean.S0047.CriticalHook
