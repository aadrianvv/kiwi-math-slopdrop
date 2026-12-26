module

public import Mathlib.Tactic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped Classical Topology BigOperators

abbrev XSpace (n : ℕ) := Fin n → ℝ

def axisTail (n : ℕ) : XSpace (n+1) →ₗ[ℝ] XSpace n where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def axisZero (n : ℕ) : XSpace (n+1) := Fin.cons 1 0

def eulerBounded {n : ℕ} (S : Set (XSpace n)) : Prop :=
  ∀ i, BddBelow ((fun x : XSpace n => x i) '' S) ∧ BddAbove ((fun x : XSpace n => x i) '' S)

structure EulerChart (n : ℕ) where
  direction : Submodule ℝ (XSpace n)
  origin : XSpace n
  window : Set direction
  open_window : IsOpen window
  convex_window : Convex ℝ window
  bounded_carrier : eulerBounded ((fun u : direction => origin+u.val) '' window)

def EulerChart.carrier {n : ℕ} (P : EulerChart n) : Set (XSpace n) :=
  (fun u : P.direction => P.origin+u.val) '' P.window

noncomputable def EulerChart.dim {n : ℕ} (P : EulerChart n) : ℕ := Module.finrank ℝ P.direction

def eulerFiber {n : ℕ} (S : Set (XSpace (n+1))) (y : XSpace n) : Set ℝ :=
  {t | Fin.cons t y ∈ S}

def tailOnDirection {n : ℕ} (P : EulerChart (n+1)) :
    P.direction →ₗ[ℝ] ((axisTail n).comp P.direction.subtype).range :=
  ((axisTail n).comp P.direction.subtype).rangeRestrict

theorem tailOnDirection_surjective {n : ℕ} (P : EulerChart (n+1)) :
    Function.Surjective (tailOnDirection P) :=
  LinearMap.surjective_rangeRestrict _

theorem axisTail_project_image {n : ℕ} (P : EulerChart (n+1)) :
    (fun z : ((axisTail n).comp P.direction.subtype).range => axisTail n P.origin + z.val) ''
      (tailOnDirection P '' P.window) = axisTail n '' P.carrier := by
  ext x
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨P.origin+u.val,⟨u,hu,rfl⟩,by rw [map_add];rfl⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨tailOnDirection P u,⟨u,hu,rfl⟩,by rw [map_add];rfl⟩

noncomputable def EulerChart.project {n : ℕ} (P : EulerChart (n+1)) : EulerChart n where
  direction := ((axisTail n).comp P.direction.subtype).range
  origin := axisTail n P.origin
  window := tailOnDirection P '' P.window
  open_window := by
    let A := tailOnDirection P
    let f := A.toContinuousLinearMap
    exact f.isOpenMap (tailOnDirection_surjective P) _ P.open_window
  convex_window := P.convex_window.linear_image (tailOnDirection P)
  bounded_carrier := by
    rw [axisTail_project_image]
    intro i
    rw [Set.image_image]
    exact P.bounded_carrier i.succ

theorem project_carrier {n : ℕ} (P : EulerChart (n+1)) :
    P.project.carrier = axisTail n '' P.carrier := axisTail_project_image P

theorem axis_tail_zero_desc {n : ℕ} (u : XSpace (n+1)) (h : axisTail n u = 0) :
    u = u 0 • axisZero n := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [axisZero]
  · have H := congrFun h j
    change u j.succ = 0 at H
    simpa [axisZero] using H

theorem dim_project {n : ℕ} (P : EulerChart (n+1)) :
    P.dim = P.project.dim + (if axisZero n ∈ P.direction then 1 else 0) := by
  classical
  have E := LinearMap.finrank_range_add_finrank_ker (tailOnDirection P)
  rw [LinearMap.range_eq_top.mpr (tailOnDirection_surjective P),finrank_top] at E
  have K : Module.finrank ℝ (tailOnDirection P).ker =
      if axisZero n ∈ P.direction then 1 else 0 := by
    by_cases h : axisZero n∈P.direction
    · let u : P.direction := ⟨axisZero n,h⟩
      have un : u ≠ 0 := by
        intro H
        have W := congrFun (congrArg Subtype.val H) 0
        simp [u,axisZero] at W
      have W : (tailOnDirection P).ker = ℝ ∙ u := by
        ext p
        constructor
        · intro hp
          have ht : axisTail n p.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
          apply Submodule.mem_span_singleton.mpr
          exact ⟨p.val 0,Subtype.ext (axis_tail_zero_desc _ ht).symm⟩
        · rintro hp
          obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hp
          apply LinearMap.mem_ker.mpr
          rw [map_smul]
          have H : tailOnDirection P u=0 := by
            apply Subtype.ext
            funext j
            change (axisZero n) j.succ = 0
            simp [axisZero]
          rw [H,smul_zero]
      rw [W,ite_eq_left h,finrank_span_singleton un]
    · have W : (tailOnDirection P).ker = ⊥ := by
        apply le_antisymm ?_ bot_le
        intro p hp
        rw [Submodule.mem_bot]
        have ht : axisTail n p.val=0 := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
        have eq := axis_tail_zero_desc p.val ht
        by_cases he : p.val 0=0
        · apply Subtype.ext
          change p.val = 0
          rw [eq,he,zero_smul]
        · exfalso
          apply h
          have H := P.direction.smul_mem (p.val 0)⁻¹ p.property
          have W' : (p.val 0)⁻¹ • p.val = axisZero n := by
            calc
              _ = (p.val 0)⁻¹ • (p.val 0 • axisZero n) := congrArg (fun x : XSpace (n+1)=> (p.val 0)⁻¹ • x) eq
              _ = _ := by rw [smul_smul,inv_mul_cancel₀ he,one_smul]
          exact W' ▸ H
      rw [W,ite_eq_right h,finrank_bot]
  rw [K] at E
  exact E.symm

#print axioms project_carrier
#print axioms dim_project
end KiwiLean.Speyer.Structure.Cells
