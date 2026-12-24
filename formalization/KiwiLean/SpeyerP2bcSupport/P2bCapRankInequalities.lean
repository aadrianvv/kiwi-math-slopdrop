module

public import KiwiLean.SpeyerP2bcSupport.ActiveCutLattice

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set
open scoped Classical

variable {E : Type*}

def freeCapRegion (r : Set E→ℤ) (C : Set E→Prop)
    (x : Set E→ℝ) (p : ℝ) (F : Set E) : Prop :=
  ∀ G, C G → capValue r x p G≤capValue r x p F

def freeCapFactorInequalities (r : Set E→ℤ) (C : Set E→Prop)
    (x : Set E→ℝ) (p : ℝ) (F : Set E) : Prop :=
  0≤capValue r x p F ∧
  (∀ Y⊆Fᶜ, x Y≤(r (F∪Y):ℝ)-r F) ∧
  (∀ U⊆F, x U+((r F:ℝ)-x F)≤(r U:ℝ)+(if C U then 0 else 1))

/-- The free-extension cap is determined by the exterior contraction
inequalities and the inside marked-restriction inequalities. -/
theorem freeCapRegion_iff_factors (r : Set E→ℤ) (C : Set E→Prop)
    (rs : Submodular r) (cut : ModularCutAxioms r C)
    (x : Set E→ℝ) (p : ℝ) (F : Set E)
    (hC : C F) (hAll : C (univ : Set E))
    (h0 : x ∅=0) (hm : ∀ F G, x F+x G=x (F∩G)+x (F∪G))
    (hf : ∀ U, x U≤r U) (hp : p≤1) (ht : x univ+p=r univ) :
    freeCapRegion r C x p F ↔ freeCapFactorInequalities r C x p F := by
  classical
  have add_of_disj (U V : Set E) (hd : Disjoint U V) :
      x (U∪V)=x U+x V := by
    have H := hm U V
    rw [Set.disjoint_iff_inter_eq_empty.mp hd,h0,zero_add] at H
    exact H.symm
  have view (U V : Set E) : x U=x (U∩V)+x (U\V) := by
    rw [←add_of_disj _ _ (disjoint_sdiff_right.mono_left inter_subset_right),
      inter_union_sdiff]
  constructor
  · intro h
    have h₀ : 0≤capValue r x p F := by
      have H := h univ hAll
      unfold capValue at H ⊢
      linarith
    refine ⟨h₀,?_ ,?_⟩
    · intro Y hY
      have H := h (F∪Y) (cut.up subset_union_left hC)
      have hd : Disjoint F Y := disjoint_compl_right.mono_right hY
      rw [capValue,capValue,add_of_disj F Y hd] at H
      linarith
    · intro U hU
      by_cases cU : C U
      · have H := h U cU
        rw [ite_eq_left cU]
        unfold capValue at H
        linarith
      · rw [ite_eq_right cU]
        unfold capValue at h₀
        linarith [hf U]
  · rintro ⟨_,hout,hin⟩ G hG
    let U := F∩G
    let Y := G\F
    have hY : Y⊆Fᶜ := fun _ h=>h.2
    have hE : F∪Y=F∪G := by
      ext a; simp only [Y,mem_union,mem_sdiff];tauto
    have d (G : Set E) : 0≤r F+r G-r (F∩G)-r (F∪G) := by
      have H := rs F G
      change r (F∩G)+r (F∪G)≤r F+r G at H
      omega
    let m : ℤ := r F+r G-r U-r (F∪G)
    have m0 : 0 ≤ m := d G
    have out := hout Y hY
    rw [hE] at out
    have ineq := hin U inter_subset_left
    have xG : x G=x U+x Y := by rw [view G F,inter_comm]
    by_cases hU : C U
    · rw [ite_eq_left hU] at ineq
      have mR : (0:ℝ) ≤ (m : ℝ) := by exact_mod_cast m0
      unfold capValue
      rw [xG]
      push_cast [m] at mR
      linarith
    · have hdm : m≠0 := by
        intro e
        apply hU
        exact cut.inter hC hG (by dsimp only [m,U] at e; omega)
      have mR : (1:ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ m by omega)
      rw [ite_eq_right hU] at ineq
      unfold capValue
      rw [xG]
      push_cast [m] at mR
      linarith

#print axioms freeCapRegion_iff_factors
end KiwiLean.Speyer.Structure.Penultimate
