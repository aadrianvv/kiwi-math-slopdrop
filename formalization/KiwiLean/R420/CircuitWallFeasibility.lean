module

public import KiwiLean.R420.CircuitExteriorPivot
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # Actual feasible bases near a wall

For every basis of rows of the support polyhedron, interpolate the would-be
vertex and test the original inequalities.  Near a fixed support, only its
tight inequalities can switch. This assertion is uniform across all bases
and applies on both sides of any support perturbation. -/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module Filter
open scoped Topology
set_option autoImplicit false
variable {V : Type*} [Fintype V] {H : Submodule ℝ (V → ℝ)} {d : ℕ}

abbrev Bases (V : Type*) (d : ℕ) := {F : Finset V // F.card=d}

structure RowFrame (H : Submodule ℝ (V→ℝ)) (d : ℕ) where
  row : Bases V d → (V → ℝ) →ₗ[ℝ] H
  on_basis : ∀ F t j, j∈F.val → (row F t).val j=t j
  determines : ∀ F : Bases V d, Determines H F.val

/-- This needs only ordinary generic interpolation of any d columns. -/
def RowFrame.ofGeneric (dim : finrank ℝ H=d)
    (generic : ∀ (F : Bases V d) (t : V→ℝ), ∃ x : H, ∀ j ∈ F.val, x.val j=t j) :
    RowFrame H d := by
  classical
  let proj (F : Bases V d) : (V→ℝ) →ₗ[ℝ] (F.val→ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  let read (F : Bases V d) := (proj F).comp H.subtype
  have bij (F : Bases V d) : Function.Bijective (read F) := by
    have onto : Function.Surjective (read F) := by
      intro b
      obtain ⟨x,eq⟩ := generic F (Function.extend (Subtype.val : F.val→V) b 0)
      refine ⟨x,funext fun j => ?_⟩
      change x.val j.val=b j
      rw [eq j.val j.property,Subtype.val_injective.extend_apply]
    have dims : finrank ℝ H=finrank ℝ (F.val→ℝ) := by
      rw [dim,finrank_pi,Fintype.card_coe,F.property]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let e (F : Bases V d) := LinearEquiv.ofBijective (read F) (bij F)
  refine ⟨fun F => (e F).symm.toLinearMap.comp (proj F),?_,?_⟩
  · intro F t j inF
    exact congrFun ((e F).apply_symm_apply ((proj F) t)) (⟨j,inF⟩ : F.val)
  intro F a b same
  apply (bij F).1
  funext j
  exact same j.val j.property

variable (R : RowFrame H d)

@[expose] def slack (F : Bases V d) (t : V→ℝ) (j : V) : ℝ := t j-(R.row F t).val j

omit [Fintype V] in
theorem slack_line (F : Bases V d) (t b : V→ℝ) (s : ℝ) (j : V) :
    slack R F (t+s • b) j=slack R F t j + s * slack R F b j := by
  simp only [slack,map_add,map_smul,Submodule.coe_add,Submodule.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem stable_scalar (a b : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, (0 ≤ a+s*b ↔ 0 ≤ a ∧ (a=0 → 0 ≤ s*b)) := by
  have lim : Tendsto (fun s : ℝ => a+s*b) (𝓝 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a) (f:=𝓝 (0:ℝ))).add
      ((tendsto_id (x:=𝓝 (0:ℝ))).mul (tendsto_const_nhds (x:=b)))
  rcases lt_trichotomy a 0 with neg|rfl|pos
  · filter_upwards [lim.eventually_lt_const neg] with s h using
      ⟨fun l => False.elim (h.not_ge l),fun r => False.elim (neg.not_ge r.1)⟩
  · exact .of_forall fun s => by simp
  filter_upwards [lim.eventually_const_lt pos] with s h using
    ⟨fun _ => ⟨pos.le,fun z => False.elim (pos.ne' z)⟩,fun _ => h.le⟩

/-- Feasibility at every nearby perturbed support, simultaneously across all bases. -/
theorem stable_bases (t b : V→ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ F : Bases V d,
      Feasible (t+s • b) (R.row F (t+s • b)) ↔ Feasible t (R.row F t) ∧
        ∀ j ∈ active t (R.row F t), 0≤s * slack R F b j := by
  classical
  have all : ∀ᶠ s : ℝ in 𝓝 0, ∀ (F : Bases V d) (j : V),
      0≤slack R F t j+s*slack R F b j ↔
      0≤slack R F t j ∧ (slack R F t j=0 → 0≤s*slack R F b j) :=
    eventually_all.mpr fun F => eventually_all.mpr fun j => stable_scalar _ _
  filter_upwards [all] with s test
  intro F
  have tight (j : V) : j∈active t (R.row F t) ↔ slack R F t j=0 := by
    rw [mem_active,slack,sub_eq_zero,eq_comm]
  have iff (j : V) :
      (R.row F (t+s • b)).val j≤(t+s • b) j ↔
       (R.row F t).val j≤t j ∧ (j∈active t (R.row F t) → 0≤s*slack R F b j) := by
    rw [← sub_nonneg]
    change 0≤slack R F (t+s • b) j ↔ _
    rw [slack_line,test,tight,slack,sub_nonneg]
  exact ⟨fun h => ⟨fun j => ((iff j).mp (h j)).1,
      fun j hj => ((iff j).mp (h j)).2 hj⟩,
      fun ⟨feas,dirs⟩ j => (iff j).mpr ⟨feas j,dirs j⟩⟩

#print axioms RowFrame.ofGeneric
#print axioms stable_bases
end KiwiLean.R420.DualPivot
