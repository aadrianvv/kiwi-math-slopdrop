module

public import KiwiLean.SpeyerP2bcSupport.ActiveCutLattice

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set Matroid
open scoped Classical

variable {E A : Type*}

def BasisActiveCut (r : Set E → ℤ) (C : Set E→Prop)
    (x : A → Set E → ℤ) (p : A → ℤ) (F : Set E) : Prop :=
  C F ∧ ∀ a, x a F+p a=r F

/-- Two active labels of a zero-interface cell close under meet and join.
A marked-element-free basis supplies the one feasible witness required. -/
theorem basis_active_cut_closed (r : Set E → ℤ) (C : Set E→Prop)
    (rs : Submodular r) (cut : ModularCutAxioms r C)
    (x : A → Set E → ℤ) (p : A → ℤ) (b₀ : A) (hb₀ : p b₀=0)
    (hmod : ∀ a F G, x a F+x a G=x a (F∩G)+x a (F∪G))
    (hfeas : ∀ F, x b₀ F ≤ r F)
    (hcut : ∀ a F, C F → x a F+p a ≤ r F)
    {F G : Set E} (hF : BasisActiveCut r C x p F) (hG : BasisActiveCut r C x p G) :
    BasisActiveCut r C x p (F∩G) ∧ BasisActiveCut r C x p (F∪G) ∧
      r F+r G=r (F∩G)+r (F∪G) := by
  have U : C (F∪G) := cut.up subset_union_left hF.1
  have hU := hcut b₀ (F∪G) U
  have hI := hfeas (F∩G)
  have f := hF.2 b₀
  have g := hG.2 b₀
  have m := hmod b₀ F G
  have S := rs F G
  change r (F∩G)+r (F∪G) ≤ r F+r G at S
  have eq : r F+r G=r (F∩G)+r (F∪G) := by omega
  have I : C (F∩G) := cut.inter hF.1 hG.1 eq
  have H (a : A) : x a (F∩G)+p a=r (F∩G) ∧ x a (F∪G)+p a=r (F∪G) := by
    have hu := hcut a (F∪G) U
    have hi := hcut a (F∩G) I
    have hf := hF.2 a
    have hg := hG.2 a
    have hm := hmod a F G
    omega
  exact ⟨⟨I,fun a=>(H a).1⟩,⟨U,fun a=>(H a).2⟩,eq⟩

/-- An active set is closed in the old matroid if every ground coordinate
occurs in some cell basis. This is the discrete substitute for the
strictly positive coordinates of a relative-interior point. -/
theorem basis_active_isFlat {E A : Type*} [Finite E] (N : Matroid E) (C : Set E → Prop)
    (T : A → Set E) (p : A → ℤ)
    (hs : ∀ a X, C X → zCard (T a∩X)+p a≤zRank N X)
    (hcl : ∀ X, C X → C (N.closure X))
    (hsupp : ∀ e∈N.E,∃ a,e∈T a)
    {F : Set E} (hF : F⊆N.E)
    (hA : BasisActiveCut (zRank N) C (fun a X=>zCard (T a∩X)) p F) :
    N.IsFlat F := by
  rw [isFlat_iff_closure_eq]
  apply Subset.antisymm _ (N.subset_closure _ hF)
  intro x hx
  by_contra hf
  obtain ⟨a,ha⟩ := hsupp x (N.closure_subset_ground _ hx)
  have hh : T a∩F ⊂ T a∩N.closure F := by
    refine (inter_subset_inter_right _ (N.subset_closure _ hF)).ssubset_of_ne ?_
    intro e
    have bad : x∈T a∩F := e.symm ▸ (show x∈T a∩N.closure F from ⟨ha,hx⟩)
    exact hf bad.2
  have hc : zCard (T a∩F)<zCard (T a∩N.closure F) := by
    change ((T a∩F).ncard : ℤ)<((T a∩N.closure F).ncard : ℤ)
    exact_mod_cast ncard_lt_ncard hh
  have K := hs a (N.closure F) (hcl F hA.1)
  have R : zRank N (N.closure F)=zRank N F := by simp [zRank]
  have H := hA.2 a
  change zCard (T a∩F)+p a=zRank N F at H
  omega

#print axioms basis_active_cut_closed
#print axioms basis_active_isFlat
end KiwiLean.Speyer.Structure.Penultimate
