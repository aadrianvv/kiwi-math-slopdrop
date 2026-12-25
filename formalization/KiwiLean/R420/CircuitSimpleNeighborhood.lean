import KiwiLean.R420.CircuitSimpleTables

/-! Simplicity of the actual polyhedron is open in the support vector:
infeasible d-bases remain infeasible, and every feasible d-basis keeps a
strict slack at each complementary coordinate. Inactive circuit
hyperplanes do not obstruct this openness. -/
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module Filter
open scoped Topology
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d : ℕ} {θ : Fin d→V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))

theorem allsimple_open_at (R : RowFrame H d) (dim : finrank ℝ H=d) (t : V→ℝ)
    (simple : ∀z : Nodes H t,(active t z.val).card=d) :
    ∀ᶠ u in 𝓝 t,∀z : Nodes H u,(active u z.val).card=d := by
  classical
  have every (F : Bases V d) : ∀ᶠ u in 𝓝 t,Feasible u (R.row F u) →
      ∀j∉F.val,(R.row F u).val j<u j := by
    by_cases ok : Feasible t (R.row F t)
    · have sub : F.val⊆active t (R.row F t) := fun j hj=>mem_active.mpr (R.on_basis F t j hj)
      let z : Nodes H t := ⟨R.row F t,ok,fun x y eq=>R.determines F x y (fun j hj=>eq j (sub hj))⟩
      have eq : F.val=active t (R.row F t) := Finset.eq_of_subset_of_card_le sub ((simple z).le.trans F.property.ge)
      have each (j : V) : ∀ᶠ u in 𝓝 t,j∉F.val → (R.row F u).val j<u j := by
        by_cases inside : j∈F.val
        · exact .of_forall fun _ h=>(h inside).elim
        have co := (continuous_apply j).comp (continuous_subtype_val.comp (R.row F).continuous_of_finiteDimensional)
        have strict := lt_of_le_of_ne (ok j) (fun zero=>inside (eq ▸ mem_active.mpr zero))
        filter_upwards [(isOpen_lt co (continuous_apply j)).mem_nhds strict] with u hu using fun _=>hu
      filter_upwards [eventually_all.mpr each] with u hu using fun _=>hu
    filter_upwards [allsimple_bases_local R t simple F] with u old using fun h=>(ok (old.mp h)).elim
  filter_upwards [eventually_all.mpr every] with u huge
  intro z
  obtain ⟨F,sub,card⟩ := Finset.exists_subset_card_eq (enough_tight z dim)
  let A : Bases V d := ⟨F,card⟩
  have row : R.row A u=z.val := R.determines A _ _ (fun j hj=>(R.on_basis A u j hj).trans
    (mem_active.mp (sub hj)).symm)
  have read := huge A (row.symm ▸ z.property.1)
  have back : active u z.val⊆F := by
    intro j hj
    by_contra hn
    have low := read j hn
    rw [row,mem_active.mp hj] at low
    exact (lt_irrefl _ low)
  exact (congrArg Finset.card (Finset.Subset.antisymm back sub)).trans card

#print axioms allsimple_open_at
end KiwiLean.R420.DualPivot
