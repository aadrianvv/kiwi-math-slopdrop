module

public import KiwiLean.SpeyerP2bcSupport.FullLossExtension

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set
open scoped Classical
variable {E : Type*}

noncomputable def capValue (r : Set E → ℤ) (x : Set E → ℝ) (p : ℝ) (F : Set E) : ℝ :=
  x F+p-r F

/-- At a feasible point with fractional marked coordinate, two active
specialization caps are modular and their union and intersection remain active. -/
theorem active_cut_closed {r : Set E → ℤ} {C : Set E → Prop} (h : Submodular r)
    (c : ModularCutAxioms r C) (x : Set E → ℝ) (p t : ℝ)
    (hp : p < 1) (ht : 0 ≤ t)
    (hmod : ∀ F G, x F+x G=x (F∪G)+x (F∩G))
    (hfeas : ∀ F, x F ≤ r F)
    (hcap : ∀ F, C F → capValue r x p F ≤ t)
    {F G : Set E} (hF : C F) (hG : C G)
    (heF : capValue r x p F=t) (heG : capValue r x p G=t) :
    C (F∩G) ∧ C (F∪G) ∧
      r F+r G=r (F∩G)+r (F∪G) ∧
      capValue r x p (F∩G)=t ∧ capValue r x p (F∪G)=t := by
  let d : ℤ := r F+r G-r (F∩G)-r (F∪G)
  have d0 : 0≤d := by
    have H := h F G
    change r (F∩G)+r (F∪G) ≤ r F+r G at H
    unfold d
    omega
  have E : (2:ℝ)*t = capValue r x p (F∪G) + capValue r x p (F∩G) - (d:ℝ) := by
    unfold capValue at *
    push_cast [d]
    linarith [hmod F G]
  have cU : C (F∪G) := c.up subset_union_left hF
  have capU := hcap _ cU
  have cI : C (F∩G) := by
    by_contra hn
    have hnd : d ≠ 0 := fun h0 => hn (c.inter hF hG (by unfold d at h0; omega))
    have D : (1:ℝ) ≤ d := by exact_mod_cast (show (1:ℤ) ≤ d by omega)
    have hval : capValue r x p (F∩G) ≤ p := by unfold capValue; linarith [hfeas (F∩G)]
    linarith
  have capI := hcap _ cI
  have D : (0:ℝ) ≤ d := by exact_mod_cast d0
  have d0' : d=0 := by exact_mod_cast (show (d:ℝ)=0 by linarith)
  refine ⟨cI,cU,?_,by linarith,by linarith⟩
  unfold d at d0'
  omega

#print axioms active_cut_closed
end KiwiLean.Speyer.Structure.Penultimate
