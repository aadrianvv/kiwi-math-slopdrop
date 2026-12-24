import Mathlib.Analysis.Complex.Polynomial.Basic
import KiwiLean.S0047.SignTransfer
import OAI.RepresentationTheory.Saxl.ShapeRigidity
import OAI.RepresentationTheory.Saxl.SpechtDuality

/-! Frobenius--Schur with the actual sign or trivial twist. A non-self-conjugate
Specht makes no contribution on the sign factor; every other signed factor
has modulus at most one. This includes the empty partition. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl
noncomputable section
open scoped Classical

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)

def chiAvg {G : Type*} [Group G] [Fintype G] (f : G→ℂ) : ℂ :=
  (Nat.card G:ℂ)⁻¹*∑g,f g

def lineWeight {n : ℕ} (sgn : Bool) (g : PermN n) : ℂ := if sgn then signC g else 1

def testLine (n : ℕ) (sgn : Bool) : Representation ℂ (PermN n) ℂ :=
  if sgn then signTwist (Representation.trivial ℂ (PermN n) ℂ) else Representation.trivial ℂ (PermN n) ℂ

lemma line_character {n : ℕ} (sgn : Bool) (g : PermN n) : (testLine n sgn).character g = lineWeight sgn g := by
  cases sgn
  · change LinearMap.trace ℂ ℂ LinearMap.id = 1
    simp
  · change LinearMap.trace ℂ ℂ (signC g • LinearMap.id) = signC g
    simp

lemma line_inverse {n : ℕ} (sgn : Bool) (g : PermN n) : lineWeight sgn g⁻¹=lineWeight sgn g := by
  cases sgn <;> simp [lineWeight]

def indicator {n : ℕ} {α : YoungDiagram} (t : Tableau n α) (sgn : Bool) : ℂ :=
  chiAvg fun g=> (spechtRep t).character (g^2)*lineWeight sgn g

def flipRank {n : ℕ} {α : YoungDiagram} (t : Tableau n α) (sgn b : Bool) :=
  Module.finrank ℂ (Representation.IntertwiningMap (testLine n sgn) (signedSquare (spechtRep t) b).toRepresentation)

lemma flip_rank_expr {n : ℕ} {α : YoungDiagram} (t : Tableau n α) (sgn b : Bool) :
    (flipRank t sgn b:ℂ) = chiAvg (fun g=>(2:ℂ)⁻¹*((spechtRep t).character g ^2+
      flipSign ℂ b*(spechtRep t).character (g^2))*lineWeight sgn g) := by
  let : Invertible (Nat.card (PermN n):ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  simpa only [flipRank,chiAvg,line_character,line_inverse] using
    (signedSquare_intertwining_rank (spechtRep t) (testLine n sgn) b)

lemma signed_indicator_eq {n : ℕ} {α : YoungDiagram} (t : Tableau n α) (sgn : Bool) :
    indicator t sgn = (flipRank t sgn true:ℂ) - (flipRank t sgn false:ℂ) := by
  rw [flip_rank_expr,flip_rank_expr]
  unfold indicator chiAvg
  rw [←mul_sub,←Finset.sum_sub_distrib]
  congr 1;apply Finset.sum_congr rfl;intro g _
  simp only [flipSign,ite_true,Bool.false_eq_true,ite_false]
  ring

lemma ordinary_indicator_eq {n : ℕ} {α : YoungDiagram} (t : Tableau n α) (sgn : Bool) :
    (flipRank t sgn true:ℂ) + (flipRank t sgn false:ℂ) =
       chiAvg (fun g=>(spechtRep t).character g^2*lineWeight sgn g) := by
  rw [flip_rank_expr,flip_rank_expr]
  unfold chiAvg
  rw [←mul_add,←Finset.sum_add_distrib]
  congr 1;apply Finset.sum_congr rfl;intro g _
  simp only [flipSign,ite_true,Bool.false_eq_true,ite_false]
  ring

lemma specht_inv {n : ℕ} {α : YoungDiagram} (t : Tableau n α) (g : PermN n) :
    (spechtRep t).character g=(spechtRep t).character g⁻¹ :=
  (congrFun (Representation.char_iso (spechtSelfDual t)) g).trans (Representation.char_dual _ _)

lemma testing_character {n : ℕ} {α : YoungDiagram} (t : Tableau n α) (sgn : Bool)
    (g : PermN n) : (spechtRep t).character g * lineWeight sgn g =
      if sgn then (spechtRep (transposeTableau t)).character g⁻¹ else (spechtRep t).character g⁻¹ := by
  cases sgn
  · simpa only [lineWeight,Bool.false_eq_true,ite_false,mul_one] using specht_inv t g
  · simp only [lineWeight,ite_true]
    calc
      _ = (signC g*(spechtRep (transposeTableau t)).character g)*signC g := by
         rw [←char_specht_transpose t g]
      _ = (spechtRep (transposeTableau t)).character g := by
         rw [mul_right_comm,signC_mul_self,one_mul]
      _ = _ := specht_inv _ _

private def equivFromSubEq {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (S T : Subrepresentation ρ) (h : S=T) : S.toRepresentation.Equiv T.toRepresentation := by
  subst T;exact .refl _

lemma tableau_equiv_of_shape {n : ℕ} {α β : YoungDiagram} (h : α=β) (t : Tableau n α) (u : Tableau n β) :
    Nonempty ((spechtRep t).Equiv (spechtRep u)) := by
  subst β
  exact ⟨equivFromSubEq _ _ (spechtSub_tableau_independent t u)⟩

lemma ordinary_indicator_rank {n : ℕ} {α : YoungDiagram} (t : Tableau n α) (sgn : Bool) :
    flipRank t sgn true + flipRank t sgn false = if sgn=true ∧ α.transpose≠α then 0 else 1 := by
  classical
  let : Invertible (Nat.card (PermN n):ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let := specht_irreducible t
  let := specht_irreducible (transposeTableau t)
  have main := ordinary_indicator_eq t sgn
  simp only [pow_two,mul_assoc,testing_character] at main
  apply Nat.cast_injective (R:=ℂ)
  rw [Nat.cast_add,main]
  cases sgn
  · simp only [Bool.false_eq_true,ite_false,false_and,Nat.cast_one]
    unfold chiAvg
    simpa only [ite_eq_left (show Nonempty ((spechtRep t).Equiv (spechtRep t)) from ⟨.refl _⟩)] using
       Representation.char_orthonormal (spechtRep t) (spechtRep t)
  · simp only [ite_true,true_and]
    unfold chiAvg
    rw [Representation.char_orthonormal]
    by_cases h:α.transpose=α
    · have eq := tableau_equiv_of_shape h (transposeTableau t) t
      simp [h,eq]
    · have ne : ¬Nonempty ((spechtRep (transposeTableau t)).Equiv (spechtRep t)) :=
        fun ⟨e⟩=>h (specht_shape_rigidity _ _ e)
      simp [h,ne]

lemma indicator_norm_le {n : ℕ} {α : YoungDiagram} (t : Tableau n α) (sgn : Bool) : ‖indicator t sgn‖≤1 := by
  have U : flipRank t sgn true + flipRank t sgn false ≤ 1 := by
    rw [ordinary_indicator_rank];split <;> omega
  rw [signed_indicator_eq]
  calc
    _ ≤ ‖(flipRank t sgn true:ℂ)‖+‖(flipRank t sgn false:ℂ)‖ := norm_sub_le _ _
    _ = ((flipRank t sgn true + flipRank t sgn false:ℕ):ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast U

lemma indicator_vanish {n : ℕ} {α : YoungDiagram} (t : Tableau n α) (h : α.transpose≠α) : indicator t true=0 := by
  have H := ordinary_indicator_rank t true
  simp only [h,ne_eq,not_false_eq_true,and_self,ite_true] at H
  have P : flipRank t true true=0 := by omega
  have Q : flipRank t true false=0 := by omega
  rw [signed_indicator_eq,P,Q];simp

#print axioms signed_indicator_eq
#print axioms ordinary_indicator_rank
#print axioms indicator_vanish
end
end KiwiLean.S0047.CriticalHook
