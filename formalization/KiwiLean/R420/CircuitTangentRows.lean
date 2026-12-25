module

public import KiwiLean.R420.CircuitActiveVariables
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Exact geometry of the translated dual facet

The tangential row space is the kernel of evaluation at the outside
ray. Expressing it on all remaining inequalities preserves rank; moving
the origin to a relative-interior point of the facet turns its feasible
rows and their *exact* faces into ordinary positive-slack support data.
-/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Submodule ℝ (V→ℝ)} {t : V→ℝ} {v : V}

abbrev Away (v : V) := {j : V // j≠v}

@[expose] def evalH (H : Submodule ℝ (V→ℝ)) (v : V) : H→ₗ[ℝ] ℝ :=
  (LinearMap.proj v).comp H.subtype

@[expose] def tangentMap (H : Submodule ℝ (V→ℝ)) (v : V) :
    (evalH H v).ker →ₗ[ℝ] (Away v→ℝ) :=
  ((LinearMap.funLeft ℝ ℝ Subtype.val).comp H.subtype).comp (evalH H v).ker.subtype

local notation "T" => LinearMap.ker (evalH H v)
local notation "K" => LinearMap.range (tangentMap H v)

omit [Fintype V] [DecidableEq V] in
theorem tangentMap_injective : Function.Injective (tangentMap H v) := by
  intro a b eq
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases same : j=v
  · subst j
    exact (LinearMap.mem_ker.mp a.property).trans (LinearMap.mem_ker.mp b.property).symm
  exact congrFun eq (⟨j,same⟩ : Away v)

omit [DecidableEq V] in
theorem tangent_rank (o : H) (nv : o.val v≠0) : finrank ℝ K+1=finrank ℝ H := by
  have sur : Function.Surjective (evalH H v) := by
    intro x
    exact ⟨(x/o.val v) • o,div_mul_cancel₀ _ nv⟩
  have rk := (evalH H v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_self] at rk
  rw [LinearMap.finrank_range_of_inj tangentMap_injective,Nat.add_comm,rk]

@[expose] def tangentSlack (t : V→ℝ) (o : H) (v : V) : Away v→ℝ := fun j => t j.val-o.val j.val

omit [Fintype V] in
theorem tangent_center (center : ∀u : H,(∀j,u.val j≤0) → u=0) :
    ∀ x : K,(∀j,x.val j≤0) → x=0 := by
  rintro ⟨_,⟨y,rfl⟩⟩ nn
  have z : y.val=0 := center y.val (fun j => by
    by_cases same : j=v
    · subst j
      exact (LinearMap.mem_ker.mp y.property).le
    exact nn (⟨j,same⟩ : Away v))
  exact Subtype.ext (show tangentMap H v y=0 from (show y=0 from Subtype.ext z) ▸ map_zero _)

theorem tangent_faces (o : H) (apex : o.val v=t v) (S : Finset (Away v)) :
    (∃ h : K,Feasible (tangentSlack t o v) h ∧ (∀j,j∈S ↔ h.val j=tangentSlack t o v j)) ↔
      ∃ x : H,Feasible t x ∧ active t x=insert v (S.map (Function.Embedding.subtype _)) := by
  classical
  have away (j : Away v) : j.val∈insert v (S.map (Function.Embedding.subtype _)) ↔ j∈S := by
    simp [j.property]
  constructor
  · rintro ⟨⟨_,⟨y,rfl⟩⟩,ok,zeros⟩
    let x := o+y.val
    have read (j : V) : x.val j=o.val j+y.val.val j := rfl
    have on : x.val v=t v := by rw [read,show y.val.val v=0 from LinearMap.mem_ker.mp y.property,add_zero,apex]
    refine ⟨x,fun j => ?_,Finset.ext fun j => ?_⟩
    · by_cases eq : j=v
      · exact eq ▸ on.le
      have e : y.val.val j≤t j-o.val j := ok (⟨j,eq⟩ : Away v)
      rw [read]; linarith
    by_cases eq : j=v
    · subst j
      exact ⟨fun _ => Finset.mem_insert_self _ _,fun _ => mem_active.mpr on⟩
    let k : Away v := ⟨j,eq⟩
    rw [mem_active,away k,zeros,read]
    change o.val j+y.val.val j=t j ↔ y.val.val j=t j-o.val j
    constructor <;> intro h <;> linarith
  rintro ⟨x,cap,activeX⟩
  have xv : x.val v=t v := mem_active.mp (activeX ▸ Finset.mem_insert_self _ _)
  let y : T := ⟨x-o,LinearMap.mem_ker.mpr (sub_eq_zero.mpr (xv.trans apex.symm))⟩
  let z : K := ⟨tangentMap H v y,y,rfl⟩
  refine ⟨z,fun j => sub_le_sub_right (cap j.val) _,fun j => ?_⟩
  have zeros : x.val j.val=t j.val ↔ j∈S := by rw [← mem_active,activeX,away]
  change j∈S ↔ x.val j.val-o.val j.val=t j.val-o.val j.val
  rw [← zeros]
  constructor <;> intro hj <;> linarith

#print axioms tangent_rank
#print axioms tangent_faces
end KiwiLean.R420.DualPivot
