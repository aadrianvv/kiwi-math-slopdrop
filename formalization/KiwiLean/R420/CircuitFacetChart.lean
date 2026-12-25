module

public import KiwiLean.R420.CircuitOutsideStar
public import KiwiLean.R420.CircuitContactChart
public import KiwiLean.R420.CircuitTangentRows

/-! # The real codimension-one link at an isolated wall

For every outside index, the restricted, centered tangent frame on its
actual neighbors exposes exactly the faces in its unchanged star. Rank,
positivity and the full boundary are all derived from the support system.
-/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module
set_option autoImplicit false
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {d : ℕ} {θ : Fin d→V→ℝ} {C : Finset V} {u t : V→ℝ} {v : V}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => Nodes H t
local notation "K" => LinearMap.range (tangentMap H v)

theorem contact_is_neighbor (R : RowFrame H d) (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (sing : N) (tightC : active t sing.val=C) (simple : ∀n : N,n≠sing → (active t n.val).card=d)
    (near : ExteriorData R t sing u) (outside : v∉C)
    (o : H) (apex : o.val v=t v) (j : Away v) :
    Contact K (tangentSlack t o v) j ↔ basisFace R u {v,j.val} := by
  classical
  constructor
  · rintro ⟨y,cap,touch⟩
    let E := active (tangentSlack t o v) y
    have jE : j∈E := mem_active.mpr touch
    have faces := (tangent_faces o apex E).mp ⟨y,cap,fun _ => mem_active⟩
    obtain ⟨x,ok,eq⟩ := faces
    obtain ⟨z,sub⟩ := extend_to_node center x ok
    have vz : v∈active t z.val := sub (eq ▸ Finset.mem_insert_self _ _)
    have jz : j.val∈active t z.val := sub (eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_map.mpr ⟨j,jE,rfl⟩))
    have ne : z≠sing := fun same => outside (tightC ▸ same ▸ vz)
    let F : Bases V d := ⟨active t z.val,simple z ne⟩
    exact ⟨F,near.2 F z ne rfl,Finset.insert_subset_iff.mpr ⟨vz,Finset.singleton_subset_iff.mpr jz⟩⟩
  intro face
  obtain ⟨x,ok,eq⟩ := (outside_star R center sing tightC simple near outside {v,j.val}
    (Finset.mem_insert_self _ _)).mp face
  have pair : active t x=insert v (({j}:Finset (Away v)).map (Function.Embedding.subtype _)) := by
    simpa only [Finset.map_singleton,Function.Embedding.subtype_apply] using eq
  obtain ⟨y,cap,zeros⟩ := (tangent_faces o apex {j}).mpr ⟨x,ok,pair⟩
  exact ⟨y,cap,(zeros j).mp (Finset.mem_singleton_self j)⟩

theorem facet_chart [Nonempty W] (R : RowFrame H d) (dim : finrank ℝ H=d)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0) (positive : ∀j,0<t j)
    (sing : N) (tightC : active t sing.val=C) (simple : ∀n : N,n≠sing → (active t n.val).card=d)
    (near : ExteriorData R t sing u) (outside : v∉C)
    (o : H) (apex : o.val v=t v) (strict : ∀j,j≠v → o.val j<t j)
    (f : W↪Away v) (neighbors : ∀j,j∈Set.range f ↔ basisFace R u {v,j.val}) :
    let L := LinearMap.range (contactMap K f (tangentSlack t o v))
    finrank ℝ L+1=d ∧ (∀x : L,(∀j,x.val j≤0) → x=0) ∧
    ∀S : Finset W,PresentedFace ((ℝ ∙ (1 : W→ℝ))⊔L) S ↔
      basisFace R u (insert v ((S.map f).map (Function.Embedding.subtype _))) := by
  classical
  let L := LinearMap.range (contactMap K f (tangentSlack t o v))
  have contacts j := (neighbors j).trans (contact_is_neighbor R center sing tightC simple near outside o apex j).symm
  have pos (j : Away v) : 0<tangentSlack t o v j := sub_pos.mpr (strict j.val j.property)
  have centred := tangent_center (v:=v) center
  refine ⟨?_,contactMap_center f contacts pos centred,fun S => ?_⟩
  · rw [contactMap_rank f contacts pos centred,tangent_rank o (apex ▸ (positive v).ne'),dim]
  rw [contactMap_faces f contacts pos centred f.injective]
  have e := tangent_faces o apex (S.map f)
  have g := outside_star R center sing tightC simple near outside
    (insert v ((S.map f).map (Function.Embedding.subtype _))) (Finset.mem_insert_self _ _)
  exact e.trans g.symm

#print axioms contact_is_neighbor
#print axioms facet_chart
end KiwiLean.R420.DualPivot
