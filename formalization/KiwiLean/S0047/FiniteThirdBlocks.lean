import KiwiLean.S0047.FinitePairBranch

/-! Three-letter block averages use the identity, the three
transpositions, and the two three-cycles. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section

def thirdSwap : PermN 3 := Equiv.swap 0 1
def thirdCycle : PermN 3 := thirdSwap * Equiv.swap 1 2

lemma swap_square : thirdSwap^2=1 := by decide
lemma cycle_square : thirdCycle^2=thirdCycle⁻¹ := by decide
lemma cycle_turn : thirdCycle⁻¹=thirdSwap*thirdCycle*thirdSwap⁻¹ := by decide

lemma swap_sign : signC thirdSwap = -1 := by
  simp [thirdSwap,signC_def,Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]

lemma cycle_sign : signC thirdCycle = 1 := by
  rw [thirdCycle,map_mul,swap_sign]
  simp [signC_def,Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]

def thirdBlock (n : ℕ) := block (show 3 ≤ n+3 by omega)

lemma class_conj {n : ℕ} (F : classFunctions n) (k g : PermN n) :
    F.val (k*g*k⁻¹) = F.val g := by
  rw [expand_class F (k*g*k⁻¹),expand_class F g]
  apply sum_congr rfl
  intro b _
  exact congrArg (_ * ·) (Representation.char_conj (spechtRep (partitionTableau b)) g k)

lemma third_conj {n : ℕ} (F : classFunctions (n+3)) (g : PermN n) (x b : PermN 3) :
    F.val (thirdBlock n (g,x*b*x⁻¹)) = F.val (thirdBlock n (g,b)) := by
  have E : (g,x*b*x⁻¹) = ((1 : PermN n),x)*(g,b)*(1,x)⁻¹ := by simp
  rw [E,map_mul,map_mul,map_inv,class_conj]

lemma third_sum (f : PermN 3 → ℂ) (h : ∀ x b, f (x*b*x⁻¹) = f b) :
    ∑ b, f b = f 1+3*f thirdSwap+2*f thirdCycle := by
  let d := thirdSwap
  let c := thirdCycle
  have E : ({1,d,c*d*c⁻¹,c⁻¹*d*(c⁻¹)⁻¹,c,c⁻¹} : Finset (PermN 3)) = univ := by
    apply Finset.eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,←Nat.card_eq_fintype_card,Nat.card_perm,Nat.card_fin]
    decide
  rw [←E,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton,h,h]
  have C : f c⁻¹ = f c := by rw [show c⁻¹=d*c*d⁻¹ from cycle_turn,h]
  rw [C]
  unfold c d
  ring

lemma third_class_sum {n : ℕ} (F : classFunctions (n+3)) (g : PermN n) :
    ∑ b, F.val (thirdBlock n (g,b)) =
    F.val (thirdBlock n (g,1))+3*F.val (thirdBlock n (g,thirdSwap))+
      2*F.val (thirdBlock n (g,thirdCycle)) :=
  third_sum _ (third_conj F g)

def thirdMean {n : ℕ} (F : classFunctions (n+3)) : classFunctions n := by
  refine ⟨fun g => (6:ℂ)⁻¹ * ∑ b, F.val (thirdBlock n (g,b)),?_⟩
  intro g h eq
  obtain ⟨k,rfl⟩ := isConj_iff.mp (isConj_of_permPartition_eq eq)
  apply congrArg ((6:ℂ)⁻¹ * ·)
  apply sum_congr rfl
  intro b _
  have E : (k*g*k⁻¹,b) = (k,(1 : PermN 3))*(g,b)*(k,1)⁻¹ := by simp
  rw [E,map_mul,map_mul,map_inv,class_conj]

lemma third_mean_value {n : ℕ} (F : classFunctions (n+3)) (g : PermN n) :
    (thirdMean F).val g =
    (6:ℂ)⁻¹ * (F.val (thirdBlock n (g,1))+3*F.val (thirdBlock n (g,thirdSwap))+
      2*F.val (thirdBlock n (g,thirdCycle))) :=
  congrArg ((6:ℂ)⁻¹ * ·) (third_class_sum F g)

#print axioms third_mean_value
end
end KiwiLean.S0047.CriticalHook
