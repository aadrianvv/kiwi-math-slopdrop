module

public import KiwiLean.SpeyerP2bcSupport.P2cPolynomialBase

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical ENat

theorem long_circuit_selects_cubic_pivot {E : Type*} [Finite E] (M : Matroid E) {C : Set E}
    (hC : M.IsCircuit C) (hne : C≠M.E) (hc : M.eRank.toNat ≤ C.ncard) :
    ∃ e∈M.E, (M ＼ {e}).IsCircuit C ∧ (M ／ {e}).Spanning C := by
  have H := congrArg ENat.toNat hC.eRk_add_one_eq
  rw [ENat.toNat_add (finite_eRk M C) (by simp : (1:ℕ∞) ≠ ⊤),ENat.toNat_one] at H
  change (M.eRk C).toNat+1=C.ncard at H
  have K : ∃ e∈M.E, e∉C ∧ zRank M (insert e C)=zRank M M.E := by
    by_cases q : M.eRk C=M.eRank
    · obtain ⟨e,he,hne⟩ := Set.exists_of_ssubset (hC.subset_ground.ssubset_of_ne hne)
      refine ⟨e,he,hne,le_antisymm (zRank_mono M (insert_subset he hC.subset_ground)) ?_⟩
      have hh := zRank_mono M (subset_insert e C)
      unfold zRank at hh ⊢
      rw [q] at hh
      simpa only [eRk_ground] using hh
    · have hlt : M.eRk C < M.eRk M.E := by rw [eRk_ground]; exact lt_of_le_of_ne (M.eRk_le_eRank C) q
      obtain ⟨e,⟨he,hne⟩,eR⟩ := M.exists_eRk_insert_eq_add_one_of_lt hlt
      refine ⟨e,he,hne,le_antisymm (zRank_mono M (insert_subset he hC.subset_ground)) ?_⟩
      unfold zRank
      rw [eR,eRk_ground,ENat.toNat_add (finite_eRk M C) (by simp : (1:ℕ∞) ≠ ⊤),ENat.toNat_one]
      omega
  obtain ⟨e,he,hno,hEq⟩ := K
  have hsub : C⊆M.E\{e} := fun i hi=>⟨hC.subset_ground hi,fun H=>hno ((mem_singleton_iff.mp H) ▸ hi)⟩
  refine ⟨e,he,delete_isCircuit_iff.mpr ⟨hC,Set.disjoint_left.mpr fun x hx hy=>(hsub hx).2 hy⟩,?_⟩
  apply (spanning_iff_eRk_le (M:=M ／ {e}) hsub).mpr
  have hR := zRank_contract_add M (singleton_subset_iff.mpr he) hsub
  have hG := zRank_contract_add M (singleton_subset_iff.mpr he)
    (Subset.rfl : M.E\{e}⊆M.E\{e})
  rw [show (M.E\{e})∪{e}=M.E by rw [union_comm,union_sdiff_cancel (singleton_subset_iff.mpr he)]] at hG
  rw [←contract_ground] at hG
  rw [union_singleton,hEq] at hR
  have X : (M ／ {e}).eRank.toNat ≤ ((M ／ {e}).eRk C).toNat := by
    unfold zRank at hR hG
    rw [eRk_ground] at hG
    omega
  have htop : (M ／ {e}).eRank ≠ ⊤ := by rw [eRank_def]; exact finite_eRk _ _
  rw [←ENat.natCast_toNat htop,←ENat.natCast_toNat (finite_eRk (M ／ {e}) C)]
  exact_mod_cast X

#print axioms long_circuit_selects_cubic_pivot
end KiwiLean.Speyer.Structure.Cells
