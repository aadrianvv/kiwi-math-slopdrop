import KiwiLean.S0047.FiniteThirdNested

/-! The two irreducible coefficient tests needed for the three-letter
block. The second test counts admissible intermediate shapes between
a two-box horizontal deletion and one single-box deletion. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl TauCeti Equiv Equiv.Perm Finset
noncomputable section
open scoped Classical

theorem third_coeff {n : ℕ} (p : Nat.Partition (n+3)) (b : Nat.Partition n) :
    charFunctional (spechtCharacter b).val (thirdMean (spechtCharacter p)).val =
      if (partitionDiagram p).InterlacedBy (partitionDiagram b) then (1:ℂ) else 0 := by
  have T := congrArg (Int.castRingHom ℂ) (cast_block_pieri (show n+3=n+3 from rfl) b p)
  change (((∑ g : PermN n, ∑ h : PermN 3,
    spechtChar b g * spechtChar p ((finCongr rfl).permCongr (finSumPerm g h)) : ℤ) : ℂ)) =
    ((if (YoungDiagram.ofPartition p).InterlacedBy (YoungDiagram.ofPartition b)
       then (n.factorial:ℤ)*Nat.factorial 3 else 0 : ℤ) : ℂ) at T
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,show Nat.factorial 3 = 6 from rfl,
    Nat.cast_ofNat,apply_ite Int.cast,Int.cast_zero] at T
  let F := thirdMean (spechtCharacter p)
  change (Nat.card (PermN n):ℂ)⁻¹ *
    (∑ g : PermN n, F.val g * (spechtRep (partitionTableau b)).character g⁻¹) = _
  have K : 6 * (∑ g : PermN n, F.val g * (spechtRep (partitionTableau b)).character g⁻¹) =
      if (partitionDiagram p).InterlacedBy (partitionDiagram b) then (n.factorial:ℂ)*6 else 0 := by
    apply Eq.trans _ T
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro g _
    have R (x : PermN 3) : (spechtChar p ((finCongr rfl).permCongr (finSumPerm g x)):ℂ) =
        (spechtCharacter p).val (thirdBlock n (g,x)) := spechtChar_eq_word_character _ (partitionTableau p) _
    simp only [R,←mul_sum]
    rw [←specht_inv,spechtChar_eq_word_character b (partitionTableau b)]
    change 6 * ((6:ℂ)⁻¹ * (∑ x, (spechtCharacter p).val (thirdBlock n (g,x))) * _) = _
    ring!
  rw [Nat.card_perm,Nat.card_fin]
  have L : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [inv_mul_eq_iff_eq_mul₀ L]
  split <;> rename_i h <;> simp only [h,ite_true,ite_false] at K <;> linear_combination K/6

def thirdPaths {n : ℕ} (p : Nat.Partition (n+3)) (b : Nat.Partition n) :=
  univ.filter (fun q : Nat.Partition (n+1) =>
    (partitionDiagram p).InterlacedBy (partitionDiagram q) ∧ partitionDiagram b ≤ partitionDiagram q)

theorem marked_coeff {n : ℕ} (p : Nat.Partition (n+3)) (b : Nat.Partition n) :
    charFunctional (spechtCharacter b).val (markedThird (spechtCharacter p)).val =
      ((thirdPaths p b).card:ℂ) := by
  let A := meanClass (n:=n+1) (partitionTableau p)
  let c (q : Nat.Partition (n+1)) := charFunctional (spechtCharacter q).val A.val
  let X (q : Nat.Partition (n+1)) := (branchClass (partitionTableau q)).val
  have E : (markedThird (spechtCharacter p)).val = ∑ q, c q • X q := by
    funext g
    rw [marked_character,Finset.sum_apply]
    exact expand_class A _
  rw [E,map_sum]
  have H (q : Nat.Partition (n+1)) :
      charFunctional (spechtCharacter b).val (c q • X q) =
      if (partitionDiagram p).InterlacedBy (partitionDiagram q) ∧ partitionDiagram b ≤ partitionDiagram q
        then (1:ℂ) else 0 := by
    unfold c X A
    rw [map_smul,smul_eq_mul,branch_coeff,mean_coeff]
    split_ifs <;> simp_all only [and_self,one_mul,mul_zero,zero_mul] <;> tauto
  simp only [H,←sum_filter]
  simp [thirdPaths]

#print axioms third_coeff
#print axioms marked_coeff
end
end KiwiLean.S0047.CriticalHook
