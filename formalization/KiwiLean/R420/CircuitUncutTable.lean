import KiwiLean.R420.CircuitFrozenChambers
import Mathlib.Topology.Order.IntermediateValue

/-! Full physical face and contact tables are constant on any connected
set cut by no circuit equation. The proof uses the actual linear slack
at each basis, including infeasible bases and inactive coordinates.
It does not assume the region is a cone of a pre-existing fan. -/
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module
open scoped Topology
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d : ℕ} {θ : Fin d→V→ℝ}

def uncut (H : Submodule ℝ (V→ℝ)) (d : ℕ) (u : V→ℝ) : Prop :=
  ∀ Q : Wall.FullCircuits V d,¬∃ x : H,∀j∈Q.val,x.val j=u j

local notation "H" => (Submodule.span ℝ (Set.range θ))

theorem uncut_table (R : RowFrame H d) (K : Set (V→ℝ)) (conn : IsPreconnected K)
    (clean : ∀u∈K,uncut H d u) {a b : V→ℝ} (ha : a∈K) (hb : b∈K) (S : Finset V) :
    basisFace R a S ↔ basisFace R b S := by
  classical
  have cmp (F : Bases V d) (j : V) : 0≤slack R F a j ↔ 0≤slack R F b j := by
    by_cases jf : j∈F.val
    · simp [slack,R.on_basis _ _ _ jf]
    let L := fun u=>slack R F u j
    have co : Continuous L := (continuous_apply j).sub ((continuous_apply j).comp
      (continuous_subtype_val.comp (R.row F).continuous_of_finiteDimensional))
    have nz (u) (hu : u∈K) : L u≠0 := by
      intro zero
      have val : (R.row F u).val j=u j := (sub_eq_zero.mp zero).symm
      let Q : Wall.FullCircuits V d := ⟨insert j F.val,by rw [Finset.card_insert_of_notMem jf,F.property]⟩
      apply clean u hu Q
      exact ⟨R.row F u,fun k hk=>(Finset.mem_insert.mp hk).elim (fun e=>e ▸ val) (R.on_basis F u k)⟩
    have one {x y : V→ℝ} (hx : x∈K) (hy : y∈K) (pos : 0≤L x) : 0≤L y := by
      by_contra! neg
      obtain ⟨v,hv,zero⟩ := conn.intermediate_value hy hx co.continuousOn ⟨neg.le,pos⟩
      exact nz v hv zero
    exact ⟨one ha hb,one hb ha⟩
  have feas (F : Bases V d) : Feasible a (R.row F a) ↔ Feasible b (R.row F b) := by
    have each (j : V) := cmp F j
    simp only [slack,sub_nonneg] at each
    exact ⟨fun h j=>(each j).mp (h j),fun h j=>(each j).mpr (h j)⟩
  constructor <;> rintro ⟨F,z,sub⟩
  · exact ⟨F,(feas F).mp z,sub⟩
  exact ⟨F,(feas F).mpr z,sub⟩

theorem uncut_contact (R : RowFrame H d) (dim : finrank ℝ H=d)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (K : Set (V→ℝ)) (conn : IsPreconnected K) (clean : ∀u∈K,uncut H d u)
    {a b : V→ℝ} (ha : a∈K) (hb : b∈K) (j : V) : Contact H a j ↔ Contact H b j := by
  rw [contact_singleton R center (simple_away dim (clean _ ha)),contact_singleton R center (simple_away dim (clean _ hb))]
  exact uncut_table R K conn clean ha hb {j}

#print axioms uncut_table
#print axioms uncut_contact
end KiwiLean.R420.DualPivot
