import KiwiLean.R420.CircuitFrozenChambers
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Any connected family whose *feasible* vertices are simple has one
physical table. In particular crossing a hyperplane associated only to
infeasible bases changes absolutely nothing. This is stronger than
constancy on the chambers of the entire hyperplane arrangement. -/
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module Filter
open scoped Topology
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d : ℕ} {θ : Fin d→V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))

theorem allsimple_bases_local (R : RowFrame H d) (t : V→ℝ)
    (simple : ∀z : Nodes H t,(active t z.val).card=d) (F : Bases V d) :
    ∀ᶠ u in 𝓝 t, Feasible u (R.row F u) ↔ Feasible t (R.row F t) := by
  classical
  have co (j : V) : Continuous (fun u=>slack R F u j) := by
    exact (continuous_apply j).sub ((continuous_apply j).comp
      (continuous_subtype_val.comp (R.row F).continuous_of_finiteDimensional))
  by_cases ok : Feasible t (R.row F t)
  · have sub : F.val⊆active t (R.row F t) := fun j hj=>mem_active.mpr (R.on_basis F t j hj)
    let z : Nodes H t := ⟨R.row F t,ok,fun x y eq=>R.determines F x y (fun j hj=>eq j (sub hj))⟩
    have eq : F.val=active t (R.row F t) := Finset.eq_of_subset_of_card_le sub ((simple z).le.trans F.property.ge)
    have all : ∀ᶠ u in 𝓝 t,∀ j,0≤slack R F u j := by
      apply eventually_all.mpr
      intro j
      by_cases inside : j∈F.val
      · exact .of_forall fun u=>by rw [slack,R.on_basis F u j inside,sub_self]
      have positive : 0<slack R F t j := sub_pos.mpr <| lt_of_le_of_ne (ok j) (fun zero=>inside (eq ▸ mem_active.mpr zero))
      filter_upwards [(isOpen_lt continuous_const (co j)).mem_nhds positive] with u hu using hu.le
    filter_upwards [all] with u hu using ⟨fun _=>ok,fun _ j=>sub_nonneg.mp (hu j)⟩
  have bad : ∃j,slack R F t j<0 := by
    by_contra! h
    exact ok fun j=>sub_nonneg.mp (h j)
  obtain ⟨j,hj⟩ := bad
  filter_upwards [(isOpen_lt (co j) continuous_const).mem_nhds hj] with u hu
  exact ⟨fun live=>(hu.not_ge (sub_nonneg.mpr (live j))).elim,fun h=>(ok h).elim⟩

theorem allsimple_table (R : RowFrame H d) (K : Set (V→ℝ)) (conn : IsPreconnected K)
    (simple : ∀t∈K,∀z : Nodes H t,(active t z.val).card=d)
    {a b : V→ℝ} (ha : a∈K) (hb : b∈K) (S : Finset V) :
    basisFace R a S ↔ basisFace R b S := by
  classical
  have eq (F : Bases V d) : Feasible a (R.row F a) ↔ Feasible b (R.row F b) := by
    let pred := fun u=>decide (Feasible u (R.row F u))
    have cont : ContinuousOn pred K := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.congr (f:=fun _=>pred t) continuousAt_const
      filter_upwards [allsimple_bases_local R t (simple t ht) F] with u e
      exact decide_eq_decide.mpr e.symm
    have q := conn.constant cont ha hb
    exact decide_eq_decide.mp q
  constructor <;> rintro ⟨F,z,sub⟩
  · exact ⟨F,(eq F).mp z,sub⟩
  exact ⟨F,(eq F).mpr z,sub⟩

#print axioms allsimple_table
end KiwiLean.R420.DualPivot
