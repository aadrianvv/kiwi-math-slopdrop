import KiwiLean.S0047.FiniteThirdCoefficients

/-! The three-letter permutation character splits into its constant
and standard summands. For a self-conjugate source the standard
summand is fixed by the sign twist. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section

def stdThird {n : ℕ} (F : classFunctions (n+3)) := markedThird F - thirdMean F

lemma std_third_value {n : ℕ} (F : classFunctions (n+3)) (g : PermN n) :
    (stdThird F).val g =
    (3:ℂ)⁻¹*(F.val (thirdBlock n (g,1))-F.val (thirdBlock n (g,thirdCycle))) := by
  change (2:ℂ)⁻¹*(F.val (thirdBlock n (g,1))+F.val (thirdBlock n (g,thirdSwap))) -
    (thirdMean F).val g = _
  rw [third_mean_value]
  ring

lemma third_weighted {n : ℕ} (F : classFunctions (n+3)) :
    weightedBlock (show 3 ≤ n+3 by omega) F.val =
      chiAvg (fun g : PermN n => (thirdMean F).val g * signC g) := by
  change chiAvg (fun u : PermN n × PermN 3 => F.val (thirdBlock n u) * signC u.1) = _
  unfold chiAvg
  rw [Nat.card_prod,show Nat.card (PermN 3) = 6 by rw [Nat.card_perm,Nat.card_fin];decide,
    Nat.cast_mul,Nat.cast_ofNat,mul_inv,Fintype.sum_prod_type]
  rw [mul_assoc,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  change (6:ℂ)⁻¹ * (∑ y, F.val (thirdBlock n (g,y)) * signC g) = _
  rw [←Finset.sum_mul,←mul_assoc]
  rfl

variable {n : ℕ} (p : Nat.Partition (n+3)) (ha : (partitionDiagram p).transpose = partitionDiagram p)

include ha in
lemma third_sign_rule (g : PermN n) (b : PermN 3) :
    (spechtCharacter p).val (thirdBlock n (g,b)) =
    signC g * signC b * (spechtCharacter p).val (thirdBlock n (g,b)) := by
  let a := partitionTableau p
  have E := char_specht_transpose a (thirdBlock n (g,b))
  rw [specht_char_shape ha (transposeTableau a) a] at E
  have B : signC (thirdBlock n (g,b)) = signC g * signC b := sign_block (N:=n+3) (r:=3) (by omega) (g,b)
  rw [B] at E
  exact E

include ha in
lemma std_third_sign (g : PermN n) :
    (stdThird (spechtCharacter p)).val g * signC g = (stdThird (spechtCharacter p)).val g := by
  have A := third_sign_rule p ha g 1
  have C := third_sign_rule p ha g thirdCycle
  rw [show signC (1:PermN 3) = 1 by simp,mul_one] at A
  rw [cycle_sign,mul_one] at C
  rw [std_third_value]
  linear_combination (C-A)/3

include ha in
lemma third_square (positive : Bool) (g : PermN n) :
    (thirdMean (splitClass (partitionTableau p) positive)).val g =
      (thirdMean (spechtCharacter p)).val g ^ 2 +
      ((stdThird (spechtCharacter p)).val g)^2 / 2 +
      flipSign ℂ positive * ((thirdMean (spechtCharacter p)).val (g^2) +
      (stdThird (spechtCharacter p)).val (g^2) / 2) := by
  let F := spechtCharacter p
  let x (g : PermN n) (b : PermN 3) := F.val (thirdBlock n (g,b))
  have E (b : PermN 3) :
      (splitClass (partitionTableau p) positive).val (thirdBlock n (g,b)) =
      (2:ℂ)⁻¹*(x g b ^ 2 + flipSign ℂ positive * x (g^2) (b^2)) := by
    unfold x
    rw [show (g^2,b^2) = (g,b)^2 by simp [pow_two],map_pow]
    rfl
  have R : x (g^2) thirdCycle⁻¹ = x (g^2) thirdCycle := by
    unfold x
    rw [cycle_turn,third_conj]
  have Z : x (g^2) thirdSwap = 0 := by
    have H := third_sign_rule p ha (g^2) thirdSwap
    have S : signC (g^2) = 1 := by rw [map_pow,pow_two,signC_mul_self]
    rw [S,swap_sign] at H
    linear_combination H/2
  have A := third_sign_rule p ha g 1
  have B := third_sign_rule p ha g thirdSwap
  have C := third_sign_rule p ha g thirdCycle
  rw [show signC (1:PermN 3) = 1 by simp,mul_one] at A
  rw [swap_sign] at B
  rw [cycle_sign,mul_one] at C
  rw [third_mean_value,E,E,E,one_pow,swap_square,cycle_square,R,
    third_mean_value,third_mean_value,std_third_value,std_third_value]
  unfold x F at *
  rw [Z]
  linear_combination -((spechtCharacter p).val (thirdBlock n (g,thirdSwap))*(A+2*C) +
    ((spechtCharacter p).val (thirdBlock n (g,1))+
    2*(spechtCharacter p).val (thirdBlock n (g,thirdCycle)))*B)/12

#print axioms third_square
#print axioms std_third_sign
end
end KiwiLean.S0047.CriticalHook
