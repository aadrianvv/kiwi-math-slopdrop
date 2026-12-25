module

public import KiwiLean.R420.CircuitDualPivot
public import KiwiLean.R420.CircuitRidgeComparison
import Mathlib.Tactic.Linarith

/-! # The exterior dual graph of a circuit wall

Vertices are defined directly from the actual support inequalities:
a feasible row is a dual vertex if its tight coordinates determine
the row. This is a finite type, without assuming the dual face lattice.
At every simple nonsingular vertex, a better feasible row leads to an
adjacent vertex by a genuine pivot.
-/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Submodule ℝ (V → ℝ)}
local notation "row" => H

@[expose] def active (t : V → ℝ) (x : row) : Finset V :=
  Finset.univ.filter fun v => x.val v=t v
omit [DecidableEq V] in
theorem mem_active {t : V → ℝ} {x : row} {v : V} : v ∈ active t x ↔ x.val v=t v := by
  simp [active]

@[expose] def Feasible (t : V → ℝ) (x : row) : Prop := ∀ j, x.val j ≤ t j

abbrev Nodes (H : Submodule ℝ (V → ℝ)) (t : V → ℝ) :=
  {x : H // Feasible t x ∧ Determines H (active t x)}

omit [DecidableEq V] in
theorem active_inj (t : V → ℝ) :
    Function.Injective (fun x : Nodes H t => active t x.val) := by
  intro x y eq
  apply Subtype.ext
  apply x.property.2
  intro j jx
  change active t x.val = active t y.val at eq
  have jy : j ∈ active t y.val := by rwa [← eq]
  exact (mem_active.mp jx).trans (mem_active.mp jy).symm

noncomputable instance nodesFintype (t : V → ℝ) : Fintype (Nodes H t) :=
  Fintype.ofInjective _ (active_inj t)

/-- Under a centered row presentation, a nonzero feasible direction
cannot be coordinatewise nonpositive; the improving edge is bounded. -/
theorem next {t : V → ℝ} (center : ∀ u : row, (∀ v, u.val v ≤ 0) → u=0)
    (x : Nodes H t) (basis : ∀ j ∈ active t x.val, ∃ u : row, CardinalAt (active t x.val) j u)
    (y : Nodes H t) (obj : row →ₗ[ℝ] ℝ) (better : obj x.val < obj y.val) :
    ∃ z : Nodes H t, obj x.val < obj z.val ∧ ∃ j ∈ active t x.val,
       ∃ k ∉ active t x.val, insert k ((active t x.val).erase j) ⊆ active t z.val ∧
          j ∉ active t z.val := by
  classical
  let F := active t x.val
  obtain ⟨j,jF,u,cardinal,pos⟩ := improving x.property.2 basis x.val y.val
    (fun v hv => (y.property.1 v).trans_eq (mem_active.mp hv).symm) obj better
  have bounded : ∃ v, 0<u.val v := by
    by_contra! h
    rw [center u h,map_zero] at pos
    exact (lt_irrefl _ pos)
  obtain ⟨α,αpos,k,kF,ku,at_k,cap,same,less⟩ := hit jF x.property.1
    (fun _ => mem_active.symm) cardinal bounded
  let p := x.val + α • u
  have readp (v : V) : p.val v=x.val.val v+α*u.val v := rfl
  have sub : insert k (F.erase j) ⊆ active t p := by
    intro v hv
    apply mem_active.mpr
    rw [readp]
    rcases Finset.mem_insert.mp hv with rfl|e
    · exact at_k
    exact same v (Finset.mem_erase.mp e).2 (Finset.mem_erase.mp e).1
  have ds := new_determines x.property.2 cardinal ku.ne'
  let z : Nodes H t := ⟨p,fun b => cap b, fun a b eq => ds a b (fun c e => eq c (sub e))⟩
  refine ⟨z,?_,j,jF,k,kF,sub,fun e => less.ne (mem_active.mp e)⟩
  change obj x.val < obj (x.val + α • u)
  rw [map_add,map_smul,smul_eq_mul]
  exact lt_add_of_pos_right _ (mul_pos αpos pos)

@[expose] def tightObjective (t : V → ℝ) (x : Nodes H t) : row →ₗ[ℝ] ℝ :=
  ∑ j ∈ active t x.val, (LinearMap.proj j : (V→ℝ) →ₗ[ℝ] ℝ).comp H.subtype

-- Each dual vertex is uniquely exposed.
omit [DecidableEq V] in
theorem unique_max {t : V → ℝ} (x y : Nodes H t) (ne : y≠x) :
    tightObjective t x y.val < tightObjective t x x.val := by
  classical
  simp only [tightObjective,LinearMap.sum_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    LinearMap.proj_apply]
  apply Finset.sum_lt_sum
  · intro j hj
    exact (y.property.1 j).trans_eq (mem_active.mp hj).symm
  by_contra! no
  apply ne
  exact Subtype.ext ((x.property.2 x.val y.val (fun j hj => le_antisymm (no j hj)
    ((y.property.1 j).trans_eq (mem_active.mp hj).symm))).symm)

#print axioms next
#print axioms unique_max
end KiwiLean.R420.DualPivot
