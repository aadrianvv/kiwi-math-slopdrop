import KiwiLean.S0047.FinitePairBranch

/-! On a self-conjugate source the two values at the right block
have disjoint support. Averaging reduces the signed test to the
character of the right-block invariant space alone. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

def pairTest {n : ℕ} (s : Bool) (f : PermN (n+2) → ℂ) :=
  chiAvg (fun u : PermN n × PermN 2 =>
    f (pairBlock n u) * signC u.1 * lineWeight s u.2)

lemma pair_test_sum {n : ℕ} (s : Bool) (f : PermN (n+2) → ℂ) :
    pairTest s f = chiAvg (fun g : PermN n => (2:ℂ)⁻¹ *
      (f (pairBlock n (g,1)) + f (pairBlock n (g,pairSwap)) * lineWeight s pairSwap) * signC g) := by
  unfold pairTest chiAvg
  rw [Nat.card_prod,show Nat.card (PermN 2) = 2 by rw [Nat.card_perm,Nat.card_fin];decide,
    Nat.cast_mul,Nat.cast_ofNat,mul_inv,Fintype.sum_prod_type]
  simp_rw [pair_sum]
  have H : lineWeight s (1:PermN 2) = 1 := by cases s <;> simp [lineWeight]
  simp only [H]
  rw [mul_assoc,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  ring

lemma pair_sign_rule {n : ℕ} {α : YoungDiagram} (a : Tableau (n+2) α)
    (ha : α.transpose = α) (g : PermN n) (b : PermN 2) :
    (spechtRep a).character (pairBlock n (g,b)) =
    signC g * signC b * (spechtRep a).character (pairBlock n (g,b)) := by
  have E := char_specht_transpose a (pairBlock n (g,b))
  rw [specht_char_shape ha (transposeTableau a) a] at E
  have B : signC (pairBlock n (g,b)) = signC g * signC b := sign_block (N:=n+2) (r:=2) (by omega) (g,b)
  rwa [B] at E

lemma separated_pair {n : ℕ} {α : YoungDiagram} (a : Tableau (n+2) α)
    (ha : α.transpose = α) (g : PermN n) :
    (spechtRep a).character (pairBlock n (g,1)) *
      (spechtRep a).character (pairBlock n (g,pairSwap)) = 0 := by
  have A := pair_sign_rule a ha g 1
  have B := pair_sign_rule a ha g pairSwap
  rw [pair_sign] at B
  rw [show signC (1:PermN 2) = 1 by simp,mul_one] at A
  linear_combination ((spechtRep a).character (pairBlock n (g,pairSwap)) * A +
    (spechtRep a).character (pairBlock n (g,1)) * B) / 2

lemma mean_square {n : ℕ} {α : YoungDiagram} (a : Tableau (n+2) α)
    (ha : α.transpose = α) (g : PermN n) :
    (meanClass a).val (g^2) = (2:ℂ)⁻¹ * (spechtRep a).character (pairBlock n (g^2,1)) := by
  have H := pair_sign_rule a ha (g^2) pairSwap
  have B : signC (g^2) = 1 := by rw [map_pow,pow_two,signC_mul_self]
  rw [B,pair_sign] at H
  have E : (spechtRep a).character (pairBlock n (g^2,pairSwap)) = 0 := by
    linear_combination H/2
  change (2:ℂ)⁻¹ * (_ + _) = _
  rw [E,add_zero]

lemma pair_unweighted {n : ℕ} {α : YoungDiagram} (a : Tableau (n+2) α)
    (ha : α.transpose = α) (p : Bool) :
    pairTest false (splitClass a p).val =
    chiAvg (fun g : PermN n => ((meanClass a).val g ^ 2 +
      flipSign ℂ p * (meanClass a).val (g^2)) * signC g) := by
  rw [pair_test_sum]
  apply congrArg chiAvg
  funext g
  let F := (spechtRep a).character
  have E (b : PermN 2) :
      (splitClass a p).val (pairBlock n (g,b)) =
      (2:ℂ)⁻¹*(F (pairBlock n (g,b)) ^ 2 + flipSign ℂ p * F (pairBlock n (g^2,b^2))) := by
    rw [show (g^2,b^2) = (g,b)^2 by simp [pow_two],map_pow]
    rfl
  rw [mean_square a ha g,E,E,pair_square,one_pow]
  change (2:ℂ)⁻¹ * (_ + _ * 1) * signC g =
    (((2:ℂ)⁻¹*(F (pairBlock n (g,1)) + F (pairBlock n (g,pairSwap))))^2 +
      flipSign ℂ p * ((2:ℂ)⁻¹ * F (pairBlock n (g^2,1)))) * signC g
  have Z : F (pairBlock n (g,1))*F (pairBlock n (g,pairSwap)) = 0 := separated_pair a ha g
  linear_combination -signC g * Z / 2

lemma pair_weighted {n : ℕ} {α : YoungDiagram} (a : Tableau (n+2) α)
    (ha : α.transpose = α) (p : Bool) :
    pairTest true (splitClass a p).val =
      chiAvg (fun g : PermN n => (meanClass a).val g ^ 2) := by
  rw [pair_test_sum]
  apply congrArg chiAvg
  funext g
  let F := (spechtRep a).character
  have E (b : PermN 2) :
      (splitClass a p).val (pairBlock n (g,b)) =
      (2:ℂ)⁻¹*(F (pairBlock n (g,b)) ^ 2 + flipSign ℂ p * F (pairBlock n (g^2,b^2))) := by
    rw [show (g^2,b^2) = (g,b)^2 by simp [pow_two],map_pow]
    rfl
  rw [E,E,pair_square,one_pow,show lineWeight true pairSwap = -1 from pair_sign]
  change (2:ℂ)⁻¹ * (_ + _ * -1) * signC g =
    ((2:ℂ)⁻¹*(F (pairBlock n (g,1)) + F (pairBlock n (g,pairSwap))))^2
  have A : F (pairBlock n (g,1)) = signC g * F (pairBlock n (g,1)) := by
    simpa only [show signC (1:PermN 2) = 1 by simp,mul_one] using pair_sign_rule a ha g 1
  have B : F (pairBlock n (g,pairSwap)) = signC g * -1 * F (pairBlock n (g,pairSwap)) := by
    rw [←pair_sign]
    exact pair_sign_rule a ha g pairSwap
  have Z : F (pairBlock n (g,1))*F (pairBlock n (g,pairSwap)) = 0 := separated_pair a ha g
  linear_combination -(F (pairBlock n (g,1))*A + F (pairBlock n (g,pairSwap))*B + 2*Z)/4

#print axioms pair_unweighted
#print axioms pair_weighted
end
end KiwiLean.S0047.CriticalHook
