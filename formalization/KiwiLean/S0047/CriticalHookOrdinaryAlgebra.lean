import KiwiLean.S0047.CriticalHookRestrictedTrace
import OAI.RepresentationTheory.Saxl.DominatedSupport

/-! Ordinary staircase-square multiplicities: the subgroup sign may be moved
from the left to the right block; tensor-product character orthogonality turns
this right sign into transposition of the right Young diagram. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

lemma shape_pair {n : ℕ} {a b : YoungDiagram} (t : Tableau n a) (s : Tableau n b) :
    chiAvg (fun g=>(spechtRep t).character g * (spechtRep s).character g⁻¹) =
      if a=b then (1:ℂ) else 0 := by
  let : Invertible (Nat.card (PermN n):ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let := specht_irreducible t
  let := specht_irreducible s
  unfold chiAvg
  rw [Representation.char_orthonormal]
  by_cases h:a=b
  · have K:=tableau_equiv_of_shape h.symm s t
    simp [K,h]
  · have K : ¬Nonempty ((spechtRep s).Equiv (spechtRep t)) :=
      fun ⟨e⟩=>h (specht_shape_rigidity _ _ e).symm
    simp [K,h]

lemma right_pair {n : ℕ} {a b : YoungDiagram} (t : Tableau n a) (s : Tableau n b) (p : Bool) :
    chiAvg (fun g=>(spechtRep t).character g * (spechtRep s).character g*lineWeight p g) =
      if a=(if p then b.transpose else b) then (1:ℂ) else 0 := by
  simp only [mul_assoc,testing_character]
  cases p <;> simpa using Or.resolve_right (Or.inl (shape_pair t _) : _ ∨ False) id

lemma average_of_sq_sum {I G H : Type*} [Fintype I] [Group G] [Fintype G] [Group H] [Fintype H]
    (c : I→ℂ) (A : I→G→ℂ) (B : I→H→ℂ) (L:G→ℂ) (R:H→ℂ) :
    chiAvg (fun u:G×H=>(∑i,c i*A i u.1*B i u.2)^2*(L u.1*R u.2)) =
       ∑i,∑j,(c i*c j)*(chiAvg (fun g=>A i g*A j g*L g)*chiAvg (fun g=>B i g*B j g*R g)) := by
  calc
    _ = chiAvg (fun u:G×H=> ∑i,∑j,(c i*c j)*((A i u.1*A j u.1*L u.1)*(B i u.2*B j u.2*R u.2))) := by
      apply congrArg chiAvg
      funext u
      rw [pow_two]
      simp only [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _
      ring
    _ = _ := by
      rw [avg_sum];apply Finset.sum_congr rfl;intro i _
      rw [avg_sum];apply Finset.sum_congr rfl;intro j _
      rw [avg_scale]
      exact congrArg (fun z : ℂ=>(c i*c j)*z) (avg_separate
        (fun g:G=>A i g*A j g*L g) (fun g:H=>B i g*B j g*R g))

lemma sign_block {N r : ℕ} (h:r≤N) (g:PermN (N-r) × PermN r) :
    signC (block h g)=signC g.1*signC g.2 := by
  change signC (((finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel h))).permCongr) (g.1.sumCongr g.2))=_
  simp [signC_def,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr]

lemma stair_char_sign (m : ℕ) (g : PermN (staircase m).card) :
    (spechtRep (stairTableau m)).character g = signC g*(spechtRep (stairTableau m)).character g := by
  obtain ⟨e⟩:=tableau_equiv_of_shape (staircase_transpose m) (transposeTableau (stairTableau m)) (stairTableau m)
  have hc:=congrFun (Representation.char_iso e) g
  simpa only [hc] using char_specht_transpose (stairTableau m) g

lemma move_block_sign {m r : ℕ} (hr : r≤(staircase m).card) (u : PermN ((staircase m).card-r) × PermN r) :
    (restrictedStair m r hr).character u ^2*lineWeight true u.1 =
      (restrictedStair m r hr).character u ^2*lineWeight true u.2 := by
  change (spechtRep (stairTableau m)).character (block hr u)^2*signC u.1 =
    (spechtRep (stairTableau m)).character (block hr u)^2*signC u.2
  have K:=stair_char_sign m (block hr u)
  rw [sign_block] at K
  have T:=congrArg (fun z:ℂ=>z*signC u.1) K
  have Z:=signC_mul_self u.1
  linear_combination ((spechtRep (stairTableau m)).character (block hr u))*T +
    ((spechtRep (stairTableau m)).character (block hr u))^2*(signC u.2)*Z

lemma actual_plain_restriction {m r : ℕ} (hr:r≤(staircase m).card) :
    (restrictedRank m r hr true:ℂ)+(restrictedRank m r hr false:ℂ)=
     chiAvg (fun u=>(restrictedStair m r hr).character u^2*lineWeight true u.2) := by
  let : Invertible (Nat.card (PermN ((staircase m).card-r) × PermN r):ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have eval (u : PermN ((staircase m).card-r) × PermN r) :
      (restrictedLine ((staircase m).card-r) r).character u⁻¹=lineWeight true u.1 :=
    (line_character true u.1⁻¹).trans (line_inverse true u.1)
  unfold restrictedRank chiAvg
  rw [signedSquare_intertwining_rank,signedSquare_intertwining_rank,←mul_add,←Finset.sum_add_distrib]
  congr 1;apply Finset.sum_congr rfl;intro g _
  simp only [flipSign,ite_true,Bool.false_eq_true,ite_false,eval]
  rw [←move_block_sign hr g]
  ring

#print axioms actual_plain_restriction
end
end KiwiLean.S0047.CriticalHook
