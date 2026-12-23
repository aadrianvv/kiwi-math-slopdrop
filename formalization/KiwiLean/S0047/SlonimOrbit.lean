import OAI.RepresentationTheory.Saxl.DominatedQuotient
import OAI.RepresentationTheory.Saxl.DominatedSupport
import KiwiLean.S0047.CyclicOrthogonality

/-! A concrete twisted permutation-module injection into the actual cyclic staircase
word. The averaged first tensor and the upstream quotient give an explicit left
inverse on tabloid basis vectors. No choice of a normalized orthogonal sign map. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl
open scoped TensorProduct

def base (m : ℕ) : (staircaseCyclic m).toSubmodule := by
  classical
  let := Fintype.ofFinite (columnGroup (stairRowTableau m))
  exact ∑ g : columnGroup (stairRowTableau m), signC g.val •
    (staircaseCyclic m).toRepresentation g.val ⟨staircaseWord m,mem_cyclic _ _⟩

lemma base_word (m : ℕ) : (base m).val = wordTensor _ _ _
    (polytabloid (stairRowTableau m) ⊗ₜ[ℂ] (rowAverage m).val) := by
  classical
  let := Fintype.ofFinite (columnGroup (stairRowTableau m))
  unfold base
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
  exact signed_average_staircase m

theorem base_quotient (m : ℕ)
    (J : (spechtRep (stairTableau m)).Equiv (signTwist (spechtRep (stairRowTableau m)))) :
    ∃ c : ℂ, c ≠ 0 ∧ dominatedQuotient m J (base m) = c • Pi.single (repeatedTarget m) (1:ℂ) := by
  classical
  obtain ⟨c,hc,hJ⟩ := signEquiv_rowAverage m J
  let q : ℂ := (Nat.card (columnGroup (stairRowTableau m)) : ℂ) * signC (rowReversal m).val
  have hq : q ≠ 0 := by
    apply mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos (α:=columnGroup (stairRowTableau m))).ne')
    intro hh; have h := signC_mul_self (rowReversal m).val
    rw [hh,zero_mul] at h; exact zero_ne_one h
  refine ⟨c*q,mul_ne_zero hc hq,?_⟩
  change orbitProjection (repeatedTarget m) (pairSumMap _ _ _ (pairAntiMap m J (base m).val)) = _
  rw [base_word,pairAntiMap_tensor,ambientSignMap_subtype,hJ,TensorProduct.tmul_smul,
    map_smul,map_smul,map_smul,staircase_repeated_projection,smul_smul]

/-- Equivariant orbit reconstruction from functions on the word alphabet. -/
def orbitSynthesis {n d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Equiv.Perm (Fin n)) V) (x : V) (t : Fin n → Fin d) :
    Representation.IntertwiningMap (wordRep n d) σ where
  toLinearMap := {
    toFun := fun f => ∑ g : Equiv.Perm (Fin n), f (t ∘ (g⁻¹ : Equiv.Perm (Fin n))) • σ g x
    map_add' := by intro f h; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by intro c f; simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply] }
  isIntertwining' k := by
    apply LinearMap.ext
    intro f
    change (∑ g : Equiv.Perm (Fin n), f ((t ∘ (g⁻¹ : Equiv.Perm (Fin n))) ∘ k) • σ g x) =
      σ k (∑ g : Equiv.Perm (Fin n), f (t ∘ (g⁻¹ : Equiv.Perm (Fin n))) • σ g x)
    rw [map_sum]
    simp only [map_smul,←Module.End.mul_apply,←map_mul]
    refine (Equiv.sum_comp (Equiv.mulLeft k)
      (fun g : Equiv.Perm (Fin n) => f ((t ∘ (g⁻¹ : Equiv.Perm (Fin n))) ∘ k) • σ g x)).symm.trans ?_
    apply Finset.sum_congr rfl
    intro g _
    have h : (t ∘ (((k*g)⁻¹ : Equiv.Perm (Fin n)))) ∘ k = t ∘ (g⁻¹ : Equiv.Perm (Fin n)) := by
      funext i; simp
    simp only [Equiv.coe_mulLeft,h]

theorem orbitSynthesis_quotient {n d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Equiv.Perm (Fin n)) V) (Q : Representation.IntertwiningMap σ (wordRep n d))
    (x : V) (t : Fin n → Fin d) (c : ℂ) (hx : Q x = c • Pi.single t (1:ℂ))
    (f : WordSpace n d) (w : Fin n → Fin d) :
    Q (orbitSynthesis σ x t f) w =
      ((Finset.univ.filter fun g : Equiv.Perm (Fin n) => t ∘ (g⁻¹ : Equiv.Perm (Fin n)) = w).card : ℂ) * c * f w := by
  classical
  change Q (∑ g : Equiv.Perm (Fin n), f (t ∘ (g⁻¹ : Equiv.Perm (Fin n))) • σ g x) w = _
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have h (g : Equiv.Perm (Fin n)) : Q (σ g x) = c • Pi.single (t ∘ (g⁻¹ : Equiv.Perm (Fin n))) (1:ℂ) := by
    have e := LinearMap.congr_fun (Q.isIntertwining' g) x
    change Q (σ g x) = wordRep n d g (Q x) at e
    rw [e,hx,map_smul,wordRep_single]
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [h,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  by_cases e : t ∘ (g⁻¹ : Equiv.Perm (Fin n)) = w
  · rw [e]; simp [mul_comm]
  · have ne := Ne.symm e
    change t ∘ g.symm ≠ w at e
    change w ≠ t ∘ g.symm at ne
    simp [ne,e]

#print axioms base_quotient
#print axioms orbitSynthesis_quotient
end
end KiwiLean.S0047.Slonim
