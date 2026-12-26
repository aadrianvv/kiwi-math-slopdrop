import KiwiLean.S0047.FiniteThirdSector
import KiwiLean.S0047.FinitePairFloor

/-! Expansion of the three-letter test into two sums indexed by
partitions of the remaining letters. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

def twistedTest (F : classFunctions n) (p : Bool) :=
  chiAvg (fun g : PermN n => (F.val g ^ 2 + flipSign ℂ p * F.val (g^2))*signC g)

def twistedCoeff (F : classFunctions n) (b : Nat.Partition n) :=
  charFunctional (spechtCharacter b).val F.val

lemma twisted_expansion (F : classFunctions n) (p : Bool) :
    twistedTest F p = ∑ b : Nat.Partition n, twistedCoeff F b *
      (twistedCoeff F b.conjugate + flipSign ℂ p * indicator (partitionTableau b) true) := by
  let H := F.val
  let K := twistedCoeff F
  have X (g : PermN n) : H g = ∑ b : Nat.Partition n, K b * (spechtCharacter b).val g :=
    expand_class F g
  let Y (b : Nat.Partition n) (g : PermN n) :=
    H g * (spechtCharacter b.conjugate).val g⁻¹ +
      flipSign ℂ p * ((spechtCharacter b).val (g^2)*lineWeight true g)
  have J (b : Nat.Partition n) :
      chiAvg (Y b) = K b.conjugate + flipSign ℂ p * indicator (partitionTableau b) true := by
    change chiAvg (Y b) = chiAvg (fun g => H g * (spechtCharacter b.conjugate).val g⁻¹) +
      flipSign ℂ p * chiAvg (fun g => (spechtCharacter b).val (g^2)*lineWeight true g)
    unfold Y chiAvg
    rw [sum_add_distrib,←mul_sum]
    ring
  calc
    _ = chiAvg (fun g => ∑ b : Nat.Partition n, K b * Y b g) := by
      unfold twistedTest
      apply congrArg chiAvg
      funext g
      change (H g ^ 2 + flipSign ℂ p * H (g^2))*signC g = _
      rw [pow_two]
      nth_rw 2 [X g]
      rw [X (g^2),mul_sum,mul_sum,←sum_add_distrib,sum_mul]
      apply sum_congr rfl
      intro b _
      unfold Y
      rw [←turned_character]
      simp only [lineWeight,ite_true]
      ring
    _ = _ := by
      rw [avg_sum (fun b g => K b * Y b g)]
      apply sum_congr rfl
      intro b _
      rw [avg_scale,J]

variable (p : Nat.Partition (n+3)) (ha : (partitionDiagram p).transpose = partitionDiagram p)

def thirdMult (b : Nat.Partition n) : ℂ :=
  ((thirdPaths p b).card:ℂ) -
   if (partitionDiagram p).InterlacedBy (partitionDiagram b) then 1 else 0

def stdTerm (s : Bool) (b : Nat.Partition n) : ℂ :=
  thirdMult p b * (thirdMult p b + flipSign ℂ s * indicator (partitionTableau b) true)

lemma std_coeff (b : Nat.Partition n) :
    twistedCoeff (stdThird (spechtCharacter p)) b = thirdMult p b := by
  change charFunctional (spechtCharacter b).val
    ((markedThird (spechtCharacter p)).val - (thirdMean (spechtCharacter p)).val) = _
  rw [map_sub,marked_coeff,third_coeff,thirdMult]

include ha in
lemma std_coeff_turn (b : Nat.Partition n) :
    twistedCoeff (stdThird (spechtCharacter p)) b.conjugate = thirdMult p b := by
  rw [←std_coeff]
  let F := stdThird (spechtCharacter p)
  change chiAvg (fun g => F.val g * (spechtCharacter b.conjugate).val g⁻¹) =
    chiAvg (fun g => F.val g * (spechtCharacter b).val g⁻¹)
  apply congrArg chiAvg
  funext g
  have V : (spechtCharacter b).val g = (spechtCharacter b).val g⁻¹ := specht_inv _ _
  rw [←turned_character,←V,mul_comm _ (signC g),←mul_assoc]
  exact congrArg (· * _) (std_third_sign p ha g)

include ha in
theorem third_formula (s : Bool) :
    weightedBlock (show 3 ≤ n+3 by omega) (splitClass (partitionTableau p) s).val =
      ∑ b : Nat.Partition n, (pairTerm (partitionDiagram p) false s b + stdTerm p s b / 2) := by
  let H := thirdMean (spechtCharacter p)
  let E := stdThird (spechtCharacter p)
  have A : weightedBlock (show 3 ≤ n+3 by omega) (splitClass (partitionTableau p) s).val =
      twistedTest H s + twistedTest E s / 2 := by
    rw [third_weighted]
    simp_rw [third_square p ha]
    unfold twistedTest chiAvg H E
    rw [mul_div_assoc,←mul_add,sum_div,←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro g _
    ring
  rw [A,twisted_expansion,twisted_expansion,sum_div,←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [std_coeff_turn p ha,std_coeff]
  unfold H twistedCoeff
  rw [third_coeff,third_coeff,partition_transpose]
  by_cases le : (partitionDiagram p).InterlacedBy (partitionDiagram b) <;> simp [pairTerm,stdTerm]

#print axioms third_formula
end
end KiwiLean.S0047.CriticalHook
