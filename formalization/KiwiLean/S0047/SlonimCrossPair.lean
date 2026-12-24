import OAI.RepresentationTheory.Saxl.StripReduction
import KiwiLean.S0047.SlonimOrbit
import KiwiLean.S0047.TransversalPairing
import KiwiLean.S0047.TensorPolytabloidSpan

/-! Off-transversal matrix entries of the *actual* orbit injection vanish. This proof
uses the real row average directly, not a posited matrix kernel for the cyclic module. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction
open scoped TensorProduct

def color (m : ℕ) (g : Equiv.Perm (Fin (staircase m).card)) (i : Fin (staircase m).card) : Fin m :=
  ⟨((stairTableau m) (g.symm i)).val.1,by
    exact lt_of_le_of_lt (Nat.le_add_right _ _) (mem_staircase.mp ((stairTableau m) (g.symm i)).property)⟩

theorem color_content (m : ℕ) (g : Equiv.Perm (Fin (staircase m).card)) (i : Fin m) :
    (Finset.univ.filter fun k => color m g k = i).card = m-i.val := by
  classical
  let k : Fin ((staircase m).colLen 0) := ⟨i.val,by simpa only [staircase_colLen,Nat.sub_zero] using i.isLt⟩
  let t := g.symm.trans (stairTableau m)
  have he : (Finset.univ.filter fun b => color m g b = i) =
      (Finset.univ.filter fun b => rowWord t b = k) := by
    ext b; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]; rfl
  rw [he,rowWord_content,staircase_rowLen]

def movedTableau (m : ℕ) (g : Equiv.Perm (Fin (staircase m).card)) := g.symm.trans (stairRowTableau m)

def movedAverage (m : ℕ) (g : Equiv.Perm (Fin (staircase m).card)) :=
  wordRep (staircase m).card ((staircase m).colLen 0) g (rowAverage m).val

lemma movedAverage_fixed (m : ℕ) (g k : Equiv.Perm (Fin (staircase m).card)) (hk : k ∈ columnGroup (movedTableau m g)) :
    wordRep _ _ k (movedAverage m g) = movedAverage m g := by
  let u := g⁻¹*k*g
  have hu : u ∈ columnGroup (stairRowTableau m) := by
    intro i
    have s := hk (g i)
    change ((stairRowTableau m) (g.symm (k (g i)))).val.2 = ((stairRowTableau m) (g.symm (g i))).val.2 at s
    change ((stairRowTableau m) (g.symm (k (g i)))).val.2 = ((stairRowTableau m) i).val.2
    simpa only [Equiv.symm_apply_apply] using s
  have h := congrArg (fun x : Specht (stairTableau m) => x.val) (rowAverage_fixed m ⟨u,hu⟩)
  change wordRep _ _ u (rowAverage m).val = (rowAverage m).val at h
  have e : k*g = g*u := by unfold u; group
  unfold movedAverage
  rw [←Module.End.mul_apply,←map_mul,e,map_mul,Module.End.mul_apply,h]

private lemma swap_column {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) {i j : Fin n}
    (h : (t i).val.2 = (t j).val.2) : Equiv.swap i j ∈ columnGroup t := by
  intro k
  by_cases hi : k=i
  · subst k; simpa using h.symm
  by_cases hj : k=j
  · subst k; simpa using h
  · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

lemma moved_pair_zero (m : ℕ) (g h : Equiv.Perm (Fin (staircase m).card)) (i j : Fin (staircase m).card)
    (hij : i ≠ j) (hg : color m g i = color m g j) (hh : color m h i = color m h j) :
    dotProduct (movedAverage m g) (polytabloid (movedTableau m h)) = 0 := by
  let k := Equiv.swap i j
  have e₁ : k ∈ columnGroup (movedTableau m g) := swap_column _ (i:=i) (j:=j) (congrArg Fin.val hg)
  have e₂ : k ∈ columnGroup (movedTableau m h) := swap_column _ (i:=i) (j:=j) (congrArg Fin.val hh)
  have e₃ : signC k = -1 := by simp [k,signC_def,Equiv.Perm.sign_swap hij]
  have E := wordPair_move k (movedAverage m g) (polytabloid (movedTableau m h))
  have hi : wordRep _ _ k⁻¹ (polytabloid (movedTableau m h)) = signC k⁻¹ • polytabloid (movedTableau m h) :=
    polytabloid_alternating _ ⟨k⁻¹,(columnGroup _).inv_mem e₂⟩
  rw [movedAverage_fixed _ _ _ e₁,hi,dotProduct_smul,signC_inv,e₃,smul_eq_mul,neg_one_mul] at E
  exact CharZero.neg_eq_self_iff.mp E.symm

lemma tensor_word_dot {n d e : ℕ} (a b : WordSpace n d) (c y : WordSpace n e) :
    dotProduct (wordTensor n d e (a ⊗ₜ[ℂ] c)) (wordTensor n d e (b ⊗ₜ[ℂ] y)) =
    dotProduct a b * dotProduct c y := by
  classical
  let E : (Fin n → Fin (d*e)) ≃ (Fin n → Fin d) × (Fin n → Fin e) := {
    toFun w := (splitLeft w,splitRight w)
    invFun u := mergeWords u.1 u.2
    left_inv := merge_split
    right_inv := by rintro ⟨x,y⟩; simp }
  rw [dotProduct,dotProduct,dotProduct,Finset.sum_mul_sum]
  rw [←Fintype.sum_prod_type (fun u : (Fin n → Fin d) × (Fin n → Fin e) =>
    (a u.1 * b u.1) * (c u.2 * y u.2))]
  apply Fintype.sum_equiv E
  intro w
  simp only [wordTensor_tmul,E,Equiv.coe_fn_mk]; ring

/-- Orbit vector at a labeled staircase tabloid. Its signed move does not require
a chosen normalized J: the underlying tensor is moved polytabloid times moved row average. -/
def orbitVector (m : ℕ) (g : Equiv.Perm (Fin (staircase m).card)) :=
  signTwist (staircaseCyclic m).toRepresentation g (base m)

lemma orbitVector_word (m : ℕ) (g : Equiv.Perm (Fin (staircase m).card)) :
    (orbitVector m g).val = signC g • wordTensor _ _ _
      (polytabloid (movedTableau m g) ⊗ₜ[ℂ] movedAverage m g) := by
  change signC g • wordRep _ _ g (base m).val = _
  rw [base_word,←wordTensor_equivariant]
  change signC g • wordTensor _ _ _ (wordRep _ _ g (polytabloid (stairRowTableau m)) ⊗ₜ[ℂ] movedAverage m g) = _
  rw [←polytabloid_action]; rfl

/-- A nonzero matrix coefficient between an orbit vector and the flip of a second
forces its two genuine labelings to have the precise staircase Ferrers incidence. -/
theorem flipped_entry_ferrers (m : ℕ) (g h : Equiv.Perm (Fin (staircase m).card))
    (H : dotProduct (pairFlip _ _ (orbitVector m g).val) (orbitVector m h).val ≠ 0) :
    cellCount (color m g) (color m h) = stairCell m := by
  apply tabloid_transversal _ _ (color_content m g) (color_content m h)
  intro i j e
  by_contra hij
  have zero := moved_pair_zero m g h i j hij (congrArg Prod.fst e) (congrArg Prod.snd e)
  apply H
  rw [orbitVector_word,orbitVector_word,map_smul,smul_dotProduct,dotProduct_smul,
    pairFlip_wordTensor,TensorProduct.comm_tmul,tensor_word_dot,zero,zero_mul,smul_zero,smul_zero]

#print axioms moved_pair_zero
#print axioms flipped_entry_ferrers
end
end KiwiLean.S0047.Slonim
