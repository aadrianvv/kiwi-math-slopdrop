import KiwiLean.S0047.FiniteThirdMixed
import KiwiLean.S0047.FinitePairPieri

/-! Target-side expansions for the standard three-letter test and
the trivial two-letter test, using a sign column on the other block. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl TauCeti Equiv Equiv.Perm Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

def signPartition (h : 0 < n) := conjugateHook n 0 h

lemma sign_partition_inv (h : 0 < n) (g : PermN n) :
    (spechtCharacter (signPartition h)).val g⁻¹ = signC g := by
  let t := partitionTableau (signPartition h)
  change (spechtRep t).character g⁻¹ = _
  rw [←specht_inv]
  exact (spechtChar_eq_word_character _ t g).symm.trans (actual_column_value h g)

lemma mixed_character (h : 0 < n) (q : Nat.Partition (n+3)) :
    mixedTest (spechtCharacter q) = thirdMult q (signPartition h) := by
  rw [←std_coeff]
  change chiAvg _ = chiAvg (fun g => (stdThird (spechtCharacter q)).val g *
    (spechtCharacter (signPartition h)).val g⁻¹)
  simp_rw [sign_partition_inv]

lemma mixed_coefficients (hn : 0 < n) {α : YoungDiagram}
    (a : Tableau (n+3) α) (p : Bool) :
    mixedTest (splitClass a p) =
      ∑ q : Nat.Partition (n+3), (signedMultiplicity a (partitionTableau q) p : ℂ) *
        thirdMult q (signPartition hn) := by
  let m (q : Nat.Partition (n+3)) := (signedMultiplicity a (partitionTableau q) p : ℂ)
  have ex (g : PermN (n+3)) :
      (splitClass a p).val g = ∑ q : Nat.Partition (n+3), m q * (spechtCharacter q).val g := by
    simpa only [m,split_coeff] using expand_class (splitClass a p) g
  let J (q : Nat.Partition (n+3)) (g : PermN n) :=
    (stdThird (spechtCharacter q)).val g * signC g
  calc
    _ = chiAvg (fun g => ∑ q : Nat.Partition (n+3), m q * J q g) := by
      unfold mixedTest
      apply congrArg chiAvg
      funext g
      rw [std_third_value,ex,ex,←sum_sub_distrib,mul_sum,sum_mul]
      apply sum_congr rfl
      intro q _
      unfold J
      rw [std_third_value]
      ring
    _ = _ := by
      rw [avg_sum (fun q g => m q * J q g)]
      apply sum_congr rfl
      intro q _
      rw [avg_scale]
      change m q * mixedTest (spechtCharacter q) = _
      rw [mixed_character hn]

lemma plain_character (hn : 0 < n) (q : Nat.Partition (n+2)) :
    pairTest false (spechtCharacter q).val =
      if (partitionDiagram q).InterlacedBy (partitionDiagram (signPartition hn))
        then (1:ℂ) else 0 := by
  rw [←mean_coeff (partitionTableau q),pair_test_sum]
  change chiAvg _ = chiAvg (fun g => (meanClass (partitionTableau q)).val g *
    (spechtCharacter (signPartition hn)).val g⁻¹)
  simp_rw [sign_partition_inv,show lineWeight false pairSwap = 1 from rfl,mul_one]
  rfl

lemma plain_coefficients {n : ℕ} (hn : 0 < n) {α : YoungDiagram}
    (a : Tableau (n+2) α) (p : Bool) :
    pairTest false (splitClass a p).val =
      ∑ q : Nat.Partition (n+2), if
        (partitionDiagram q).InterlacedBy (partitionDiagram (signPartition hn))
        then (signedMultiplicity a (partitionTableau q) p : ℂ) else 0 := by
  let m (q : Nat.Partition (n+2)) := (signedMultiplicity a (partitionTableau q) p : ℂ)
  have ex (g : PermN (n+2)) :
      (splitClass a p).val g = ∑ q : Nat.Partition (n+2), m q * (spechtCharacter q).val g := by
    simpa only [m,split_coeff] using expand_class (splitClass a p) g
  let J (q : Nat.Partition (n+2)) (u : PermN n × PermN 2) :=
    (spechtCharacter q).val (pairBlock n u) * signC u.1 * lineWeight false u.2
  calc
    _ = chiAvg (fun u => ∑ q : Nat.Partition (n+2), m q * J q u) := by
      apply congrArg chiAvg
      funext u
      rw [ex,sum_mul,sum_mul]
      apply sum_congr rfl
      intro q _
      unfold J
      ring
    _ = _ := by
      rw [avg_sum (fun q u => m q * J q u)]
      apply sum_congr rfl
      intro q _
      rw [avg_scale]
      change m q * pairTest false (spechtCharacter q).val = _
      rw [plain_character hn]
      split <;> simp [m]

#print axioms mixed_coefficients
#print axioms plain_coefficients
end
end KiwiLean.S0047.CriticalHook
