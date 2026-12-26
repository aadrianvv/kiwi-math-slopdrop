import KiwiLean.S0047.FiniteThirdExpansion

/-! The two-sided sign test on the three-letter block. Its horizontal
part is an ordinary squared character norm and its standard part is
the opposite signed standard contribution. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

def diagonalTest (f : PermN (n+3) → ℂ) :=
  chiAvg (fun u : PermN n × PermN 3 => f (thirdBlock n u) * signC u.1 * signC u.2)

def altValue (F : classFunctions (n+3)) (g : PermN n) :=
  (6:ℂ)⁻¹*(F.val (thirdBlock n (g,1))-3*F.val (thirdBlock n (g,thirdSwap))+
    2*F.val (thirdBlock n (g,thirdCycle)))

lemma diagonal_avg (F : classFunctions (n+3)) :
    diagonalTest F.val = chiAvg (fun g : PermN n => altValue F g * signC g) := by
  unfold diagonalTest chiAvg
  rw [Nat.card_prod,show Nat.card (PermN 3) = 6 by rw [Nat.card_perm,Nat.card_fin];decide,
    Nat.cast_mul,Nat.cast_ofNat,mul_inv,Fintype.sum_prod_type]
  rw [mul_assoc,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  let f (b : PermN 3) := F.val (thirdBlock n (g,b))*signC g*signC b
  have E (x b : PermN 3) : f (x*b*x⁻¹) = f b := by
    unfold f
    rw [third_conj,map_mul,map_mul,map_inv,mul_comm (signC x),mul_assoc]
    simp [mul_assoc]
  change (6:ℂ)⁻¹ * (∑ b, f b) = _
  rw [third_sum f E]
  unfold f altValue
  rw [show signC (1:PermN 3) = 1 by simp,swap_sign,cycle_sign]
  ring

variable (p : Nat.Partition (n+3)) (ha : (partitionDiagram p).transpose = partitionDiagram p)

include ha in
lemma diagonal_square (s : Bool) (g : PermN n) :
    altValue (splitClass (partitionTableau p) s) g * signC g =
      (thirdMean (spechtCharacter p)).val g ^ 2 +
      ((stdThird (spechtCharacter p)).val g ^ 2 +
       flipSign ℂ (!s) * (stdThird (spechtCharacter p)).val (g^2)) * signC g / 2 := by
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
  have turn : flipSign ℂ (!s) = -flipSign ℂ s := by cases s <;> simp [flipSign]
  have K : (x g 1+2*x g thirdCycle) * x g thirdSwap = 0 := by
    unfold x F
    linear_combination ((spechtCharacter p).val (thirdBlock n (g,thirdSwap))*(A+2*C) +
      ((spechtCharacter p).val (thirdBlock n (g,1))+2*(spechtCharacter p).val (thirdBlock n (g,thirdCycle)))*B)/2
  rw [altValue,E,E,E,one_pow,swap_square,cycle_square,R,third_mean_value,
    std_third_value,std_third_value,turn]
  unfold x F at *
  linear_combination -((spechtCharacter p).val (thirdBlock n (g,1))+
    2*(spechtCharacter p).val (thirdBlock n (g,thirdCycle)))*(A+2*C)/36 -
    (spechtCharacter p).val (thirdBlock n (g,thirdSwap))*B/4 - K/6

#print axioms diagonal_square
end
end KiwiLean.S0047.CriticalHook
