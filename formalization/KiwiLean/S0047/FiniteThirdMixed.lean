import KiwiLean.S0047.FiniteThirdExpansion

/-! Testing against the standard representation of the three letters
introduces a product of the horizontal and standard characters. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

def mixedTest (F : classFunctions (n+3)) := chiAvg (fun g => (stdThird F).val g * signC g)

lemma product_expansion (F G : classFunctions n) :
    chiAvg (fun g => F.val g * G.val g) = ∑ b : Nat.Partition n, twistedCoeff F b * twistedCoeff G b := by
  let K := twistedCoeff F
  have X (g : PermN n) : F.val g = ∑ b : Nat.Partition n, K b * (spechtCharacter b).val g :=
    expand_class F g
  let Y (b : Nat.Partition n) (g : PermN n) := G.val g * (spechtCharacter b).val g⁻¹
  calc
    _ = chiAvg (fun g => ∑ b : Nat.Partition n, K b * Y b g) := by
      apply congrArg chiAvg
      funext g
      rw [X g,sum_mul]
      apply sum_congr rfl
      intro b _
      have V : (spechtCharacter b).val g = (spechtCharacter b).val g⁻¹ := specht_inv _ _
      unfold Y
      rw [V]
      ring
    _ = _ := by
      rw [avg_sum (fun b g => K b * Y b g)]
      apply sum_congr rfl
      intro b _
      rw [avg_scale]
      rfl

variable (p : Nat.Partition (n+3)) (ha : (partitionDiagram p).transpose = partitionDiagram p)

include ha in
lemma mixed_square (s : Bool) (g : PermN n) :
    (stdThird (splitClass (partitionTableau p) s)).val g * signC g =
      2*((thirdMean (spechtCharacter p)).val g * (stdThird (spechtCharacter p)).val g) +
      ((stdThird (spechtCharacter p)).val g ^ 2 +
       flipSign ℂ s * (stdThird (spechtCharacter p)).val (g^2)) * signC g / 2 := by
  let F := spechtCharacter p
  let x (g : PermN n) (b : PermN 3) := F.val (thirdBlock n (g,b))
  have E (b : PermN 3) :
      (splitClass (partitionTableau p) s).val (thirdBlock n (g,b)) =
      (2:ℂ)⁻¹*(x g b ^ 2 + flipSign ℂ s * x (g^2) (b^2)) := by
    unfold x
    rw [show (g^2,b^2) = (g,b)^2 by simp [pow_two],map_pow]
    rfl
  have R : x (g^2) thirdCycle⁻¹ = x (g^2) thirdCycle := by
    unfold x
    rw [cycle_turn,third_conj]
  have A := third_sign_rule p ha g 1
  have B := third_sign_rule p ha g thirdSwap
  have C := third_sign_rule p ha g thirdCycle
  rw [show signC (1:PermN 3) = 1 by simp,mul_one] at A
  rw [swap_sign] at B
  rw [cycle_sign,mul_one] at C
  have K : (x g 1-x g thirdCycle) * x g thirdSwap = 0 := by
    unfold x F
    linear_combination ((spechtCharacter p).val (thirdBlock n (g,thirdSwap))*(A-C) +
      ((spechtCharacter p).val (thirdBlock n (g,1))-(spechtCharacter p).val (thirdBlock n (g,thirdCycle)))*B)/2
  have V := std_third_sign p ha g
  rw [std_third_value] at V
  rw [std_third_value,E,E,one_pow,cycle_square,R,third_mean_value,
    std_third_value,std_third_value]
  unfold x F at *
  linear_combination ((spechtCharacter p).val (thirdBlock n (g,1))+
    2*(spechtCharacter p).val (thirdBlock n (g,thirdCycle)))*V/3 - K/3

def mixedTerm (s : Bool) (b : Nat.Partition n) : ℂ :=
  (if (partitionDiagram p).InterlacedBy (partitionDiagram b) then 2 * thirdMult p b else 0) +
  stdTerm p s b / 2

include ha in
theorem mixed_formula (s : Bool) :
    mixedTest (splitClass (partitionTableau p) s) =
      ∑ b : Nat.Partition n, mixedTerm p s b := by
  let H := thirdMean (spechtCharacter p)
  let E := stdThird (spechtCharacter p)
  have A : mixedTest (splitClass (partitionTableau p) s) =
      2*chiAvg (fun g => H.val g * E.val g) + twistedTest E s / 2 := by
    unfold mixedTest
    simp_rw [mixed_square p ha]
    unfold twistedTest chiAvg H E
    rw [mul_left_comm (2:ℂ),mul_div_assoc,←mul_add,mul_sum _ _ (2:ℂ),sum_div,←sum_add_distrib]
  rw [A,product_expansion,twisted_expansion,mul_sum,sum_div,←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [std_coeff_turn p ha,std_coeff]
  unfold H twistedCoeff
  rw [third_coeff,mixedTerm,stdTerm]
  split <;> simp

#print axioms mixed_formula
end
end KiwiLean.S0047.CriticalHook
