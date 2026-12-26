import KiwiLean.S0047.CriticalHookPieriActual
import KiwiLean.S0047.CriticalHookLRStep

/-! One-box branching for the literal polytabloid character.
The restriction is taken on the left block fixing the last letter. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl TauCeti Equiv Equiv.Perm Finset
noncomputable section
open scoped Classical

def oneBlock (n : ℕ) : PermN n →* PermN (n+1) where
  toFun g := block (show 1 ≤ n+1 by omega) (g,1)
  map_one' := map_one _
  map_mul' g h := by
    rw [←map_mul]
    simp

def branchClass {n : ℕ} {α : YoungDiagram} (a : Tableau (n+1) α) : classFunctions n := by
  refine ⟨fun g => (spechtRep a).character (oneBlock n g),?_⟩
  intro g h eq
  obtain ⟨k,rfl⟩ := isConj_iff.mp (isConj_of_permPartition_eq eq)
  simp only [map_mul,map_inv,Representation.char_conj]

theorem branch_coeff {n : ℕ} {α : YoungDiagram} (a : Tableau (n+1) α)
    (b : Nat.Partition n) :
    charFunctional (spechtCharacter b).val (branchClass a).val =
      if partitionDiagram b ≤ α then (1:ℂ) else 0 := by
  have size : α.card = n+1 := by simpa using (Fintype.card_congr a).symm
  let p := α.toPartition size
  have E : partitionDiagram p = α := YoungDiagram.ofPartition_toPartition size
  have T := congrArg (Int.castRingHom ℂ) (cast_block_pieri (show n+1=n+1 from rfl) b p)
  let : Unique (PermN 1) := uniqueOfSubsingleton 1
  change (((∑ g : PermN n, ∑ h : PermN 1,
    spechtChar b g * spechtChar p ((finCongr rfl).permCongr (finSumPerm g h)) : ℤ) : ℂ)) =
    ((if (YoungDiagram.ofPartition p).InterlacedBy (YoungDiagram.ofPartition b)
       then (n.factorial:ℤ)*Nat.factorial 1 else 0 : ℤ) : ℂ) at T
  simp only [Fintype.sum_unique,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Nat.factorial_one,
    Nat.cast_one,mul_one,apply_ite Int.cast,Int.cast_zero,propext (simple_horizontal b p),E] at T
  change (Nat.card (PermN n):ℂ)⁻¹ *
    (∑ g : PermN n, (spechtRep a).character (oneBlock n g) *
      (spechtRep (partitionTableau b)).character g⁻¹) = _
  have K : (∑ g : PermN n, (spechtRep a).character (oneBlock n g) *
      (spechtRep (partitionTableau b)).character g⁻¹) =
      if partitionDiagram b ≤ α then (n.factorial:ℂ) else 0 := by
    apply Eq.trans _ T
    apply sum_congr rfl
    intro g _
    have R : (spechtChar p (oneBlock n g):ℂ) = (spechtRep a).character (oneBlock n g) :=
      char_of_diagram size a _
    rw [←R,←specht_inv,spechtChar_eq_word_character b (partitionTableau b),mul_comm]
    rfl
  rw [K,Nat.card_perm,Nat.card_fin]
  split <;> simp [Nat.factorial_ne_zero]

theorem branch_expansion {n : ℕ} {α : YoungDiagram} (a : Tableau (n+1) α) (g : PermN n) :
    (spechtRep a).character (oneBlock n g) =
      ∑ b : Nat.Partition n, if partitionDiagram b ≤ α then (spechtCharacter b).val g else 0 := by
  have expand (F : classFunctions n) : F.val g =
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
  exact (expand (branchClass a)).trans (by simp only [branch_coeff,ite_mul,one_mul,zero_mul])

#print axioms branch_expansion
end
end KiwiLean.S0047.CriticalHook
