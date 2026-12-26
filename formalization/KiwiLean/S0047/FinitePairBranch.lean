import KiwiLean.S0047.FiniteCornerSector

/-! The character on the left block after taking invariants under
the transposition of the last two letters. Pieri's identity gives
one term for every horizontal two-box deletion. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl TauCeti Equiv Equiv.Perm Finset
noncomputable section
open scoped Classical

def pairSwap : PermN 2 := Equiv.swap 0 1

theorem pair_square : pairSwap ^ 2 = 1 := by rw [pow_two,pairSwap,Equiv.swap_mul_self]
theorem pair_sign : signC pairSwap = -1 := by
  simp [pairSwap,signC_def,Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]

theorem pair_sum (f : PermN 2 → ℂ) : ∑ g, f g = f 1 + f pairSwap := by
  have ne : (1 : PermN 2) ≠ pairSwap := by
    intro h
    have := pair_sign
    rw [←h] at this
    norm_num at this
  have E : ({1,pairSwap} : Finset (PermN 2)) = univ := by
    apply Finset.eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem (by simp [ne]),card_singleton,card_univ,←Nat.card_eq_fintype_card,
      Nat.card_perm,Nat.card_fin]
    decide
  rw [←E,sum_insert (by simp [ne]),sum_singleton]

def pairBlock (n : ℕ) := block (show 2 ≤ n+2 by omega)

def meanClass {n : ℕ} {α : YoungDiagram} (a : Tableau (n+2) α) : classFunctions n := by
  let F := (spechtRep a).character
  refine ⟨fun g => (2:ℂ)⁻¹*(F (pairBlock n (g,1)) + F (pairBlock n (g,pairSwap))),?_⟩
  intro g h eq
  obtain ⟨k,rfl⟩ := isConj_iff.mp (isConj_of_permPartition_eq eq)
  have H (b : PermN 2) : F (pairBlock n (k*g*k⁻¹,b)) = F (pairBlock n (g,b)) := by
    have E : (k*g*k⁻¹,b) = (k,(1 : PermN 2))*(g,b)*(k,1)⁻¹ := by simp
    rw [E,map_mul,map_mul,map_inv]
    exact Representation.char_conj _ _ _
  simp only [H]

theorem mean_coeff {n : ℕ} {α : YoungDiagram} (a : Tableau (n+2) α)
    (b : Nat.Partition n) :
    charFunctional (spechtCharacter b).val (meanClass a).val =
      if α.InterlacedBy (partitionDiagram b) then (1:ℂ) else 0 := by
  have size : α.card = n+2 := by simpa using (Fintype.card_congr a).symm
  let p := α.toPartition size
  have E : YoungDiagram.ofPartition p = α := YoungDiagram.ofPartition_toPartition size
  have T := congrArg (Int.castRingHom ℂ) (cast_block_pieri (show n+2=n+2 from rfl) b p)
  change (((∑ g : PermN n, ∑ h : PermN 2,
    spechtChar b g * spechtChar p ((finCongr rfl).permCongr (finSumPerm g h)) : ℤ) : ℂ)) =
    ((if (YoungDiagram.ofPartition p).InterlacedBy (YoungDiagram.ofPartition b)
       then (n.factorial:ℤ)*Nat.factorial 2 else 0 : ℤ) : ℂ) at T
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,show Nat.factorial 2 = 2 from rfl,
    Nat.cast_ofNat,apply_ite Int.cast,Int.cast_zero,E] at T
  change (Nat.card (PermN n):ℂ)⁻¹ *
    (∑ g : PermN n, (meanClass a).val g *
      (spechtRep (partitionTableau b)).character g⁻¹) = _
  have K : 2 * (∑ g : PermN n, (meanClass a).val g *
      (spechtRep (partitionTableau b)).character g⁻¹) =
      if α.InterlacedBy (partitionDiagram b) then (n.factorial:ℂ)*2 else 0 := by
    apply Eq.trans _ T
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro g _
    have R (x : PermN 2) : (spechtChar p ((finCongr rfl).permCongr (finSumPerm g x)):ℂ) =
        (spechtRep a).character (pairBlock n (g,x)) := char_of_diagram size a _
    rw [pair_sum,←specht_inv,spechtChar_eq_word_character b (partitionTableau b),R,R]
    change 2 * ((2:ℂ)⁻¹ * (_ + _) * _) = _
    ring!
  rw [Nat.card_perm,Nat.card_fin]
  have L : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [inv_mul_eq_iff_eq_mul₀ L]
  split <;> rename_i h <;> simp only [h,ite_true,ite_false] at K <;> linear_combination K/2

theorem expand_class {n : ℕ} (F : classFunctions n) (g : PermN n) : F.val g =
    ∑ p : Nat.Partition n, charFunctional (spechtCharacter p).val F.val * (spechtCharacter p).val g := by
  have B : F ∈ Submodule.span ℂ (Set.range (spechtCharacter (n:=n))) := by
    rw [spechtCharacter_span];trivial
  induction B using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q,rfl⟩ := hx
    simp [spechtCharacter_orthonormal]
  | zero => simp
  | add x y _ _ ix iy =>
    simpa only [Submodule.coe_add,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib] using
      congrArg₂ (·+·) ix iy
  | smul c x _ ix =>
    simpa only [Submodule.coe_smul,Pi.smul_apply,map_smul,smul_eq_mul,←Finset.mul_sum,mul_assoc]
      using congrArg (c*·) ix

#print axioms mean_coeff
end
end KiwiLean.S0047.CriticalHook
