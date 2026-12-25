module

public import KiwiLean.R420.CircuitAffineFaces
import Mathlib.Tactic.Linarith

/-! # Removing genuinely inactive inequalities, all at once

In support coordinates with a strictly feasible origin, the inequalities
that are sharp at some feasible row already imply every other inequality.
If a candidate row violates one, the first point on its segment from zero
to leave feasibility lies on an active inequality, and that inequality
must itself have been violated. This also preserves centeredness and row
rank when a genuine facet or vertex figure is reindexed. -/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module
set_option autoImplicit false
variable {V : Type*} [Fintype V] {H : Submodule ℝ (V→ℝ)} {t : V→ℝ}

@[expose] def Contact (H : Submodule ℝ (V→ℝ)) (t : V→ℝ) (j : V) : Prop :=
  ∃ x : H, Feasible t x ∧ x.val j=t j

theorem feasible_by_contact (positive : ∀ j,0<t j) (x : H) :
    Feasible t x ↔ ∀ j, Contact H t j → x.val j≤t j := by
  classical
  refine ⟨fun ok j _ => ok j,?_⟩
  intro tested j
  by_contra! violates
  let P := Finset.univ.filter fun k => 0<x.val k
  have pm (k : V) : k∈P ↔ 0<x.val k := by simp [P]
  have jp : j∈P := (pm j).mpr ((positive j).trans violates)
  obtain ⟨k,kP,least⟩ := Finset.exists_min_image P (fun k => t k/x.val k) ⟨j,jp⟩
  let a := t k/x.val k
  have kp := (pm k).mp kP
  have ap : 0<a := div_pos (positive _) kp
  have one : a<1 := (least j jp).trans_lt ((div_lt_one ((pm j).mp jp)).mpr violates)
  have hits : a*x.val k=t k := div_mul_cancel₀ _ kp.ne'
  have allFit : Feasible t (a • x) := by
    intro w
    change a*x.val w≤t w
    by_cases wp : 0<x.val w
    · exact (le_div_iff₀ wp).mp (least w ((pm w).mpr wp))
    exact (mul_nonpos_of_nonneg_of_nonpos ap.le (not_lt.mp wp)).trans (positive _).le
  have ok := tested k ⟨a • x,allFit,hits⟩
  exact (not_lt_of_ge ok) (by nlinarith [mul_pos (sub_pos.mpr one) kp,hits])

theorem centered_by_contact (positive : ∀ j,0<t j)
    (center : ∀u : H,(∀j,u.val j≤0) → u=0) (x : H)
    (sign : ∀ j, Contact H t j → x.val j≤0) : x=0 := by
  apply center
  intro j
  by_contra! pos
  let a := t j/x.val j+1
  have pa : 0≤a := add_nonneg (div_nonneg (positive j).le pos.le) zero_le_one
  have fit : Feasible t (a • x) := (feasible_by_contact positive _).mpr (fun w h =>
    (mul_nonpos_of_nonneg_of_nonpos pa (sign w h)).trans (positive _).le)
  have bad := fit j
  change (t j/x.val j+1)*x.val j≤t j at bad
  rw [add_mul,one_mul,div_mul_cancel₀ _ pos.ne'] at bad
  linarith

theorem contact_determine (positive : ∀j,0<t j) (center : ∀u : H,(∀j,u.val j≤0) → u=0)
    (x y : H) (eq : ∀j, Contact H t j → x.val j=y.val j) : x=y := by
  apply sub_eq_zero.mp
  apply centered_by_contact positive center
  intro j hj
  change x.val j-y.val j≤0
  exact (sub_eq_zero.mpr (eq j hj)).le

/-- A face exposed using only the actual inequalities pulls back to the full
ambient presentation; the deleted indices cannot belong to it. -/
theorem contact_face {W : Type*} [Fintype W] (f : W→V) (inj : Function.Injective f)
    (live : ∀ j,j∈Set.range f ↔ Contact H t j) (positive : ∀j,0<t j)
    (S : Finset W) :
    (∃ x : H,(∀ w,x.val (f w)≤t (f w)) ∧ (∀ w,w∈S ↔ x.val (f w)=t (f w))) ↔
      ∃ x : H,Feasible t x ∧ (∀j,j∈S.map ⟨f,inj⟩ ↔ x.val j=t j) := by
  classical
  constructor
  · rintro ⟨x,vals,zeros⟩
    have cap : Feasible t x := (feasible_by_contact positive _).mpr (fun j hj => by
      obtain ⟨w,rfl⟩ := (live j).mpr hj
      exact vals w)
    refine ⟨x,cap,fun j => ⟨?_,?_⟩⟩
    · rintro hj
      obtain ⟨w,ws,rfl⟩ := Finset.mem_map.mp hj
      exact (zeros w).mp ws
    intro touch
    obtain ⟨w,rfl⟩ := (live j).mpr ⟨x,cap,touch⟩
    exact Finset.mem_map.mpr ⟨w,(zeros w).mpr touch,rfl⟩
  rintro ⟨x,cap,zeros⟩
  refine ⟨x,fun w => cap (f w),fun w => ?_⟩
  rw [← zeros]
  exact ⟨fun ws => Finset.mem_map.mpr ⟨w,ws,rfl⟩,fun e => by
    obtain ⟨u,us,eq⟩ := Finset.mem_map.mp e
    exact inj eq ▸ us⟩

#print axioms feasible_by_contact
#print axioms contact_face
end KiwiLean.R420.DualPivot
