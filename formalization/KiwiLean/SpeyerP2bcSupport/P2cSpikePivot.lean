module

public import KiwiLean.SpeyerP2bcSupport.P2cCircumferenceGate

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical ENat

set_option maxRecDepth 25000
set_option maxHeartbeats 1000000

def spikeMask (i : Fin 10) : ℕ := ![1,2,4,8,16,30,29,27,23,15] i

def spikeParity (s : Finset (Fin 10)) (k : Fin 5) : ℕ :=
  (∑ i∈s, if (spikeMask i).testBit k.val then 1 else 0) % 2

def spikeIndep (s : Finset (Fin 10)) : Prop :=
  ∀ t∈s.powerset.erase ∅, ∃ k : Fin 5, spikeParity t k=1

instance (s : Finset (Fin 10)) : Decidable (spikeIndep s) :=
  inferInstanceAs (Decidable (∀ t∈s.powerset.erase ∅, ∃ k : Fin 5, spikeParity t k=1))

def spikeUnitBasis : Finset (Fin 10) := {0,1,2,3,4}
def spikeCircuit : Finset (Fin 10) := {1,2,3,4,5}

theorem spikeUnitBasis_indep : spikeIndep spikeUnitBasis := by decide
theorem spikeCircuit_dependent : ¬spikeIndep spikeCircuit := by decide
theorem spikeCircuit_erase_indep : ∀ i∈spikeCircuit, spikeIndep (spikeCircuit.erase i) := by decide
theorem spikeUnitBasis_erase_le : spikeUnitBasis.erase 0⊆spikeCircuit := by decide

variable {E : Type*} [Finite E]

/-- The mask representation of the tipless rank-five binary spike yields
a legal spanning-circuit pivot for the cubic induction. -/
theorem rank_five_spike_pivot (M : Matroid E) (r : M.eRank.toNat=5)
    (f : Fin 10 ↪ E) (hf : range f=M.E)
    (hrep : ∀ s : Finset (Fin 10), M.Indep (f '' (s : Set (Fin 10))) ↔ spikeIndep s) :
    ∃ e∈M.E, ∃ C, (M ＼ {e}).IsCircuit C ∧ (M ／ {e}).Spanning C := by
  let e := f 0
  let C := f '' (spikeCircuit : Set (Fin 10))
  let I := f '' (spikeUnitBasis : Set (Fin 10))
  have hC : C⊆M.E := hf ▸ image_subset_range _ _
  have hI : I⊆M.E := hf ▸ image_subset_range _ _
  have he : e∈M.E := hf ▸ mem_range_self 0
  have heC : e∉C := by
    rintro ⟨i,hi,eq⟩
    have H := f.injective eq
    subst i
    exact (by decide : (0 : Fin 10)∉spikeCircuit) hi
  have hIn : M.Indep I := (hrep spikeUnitBasis).mpr spikeUnitBasis_indep
  have hg (j : Fin 10) (s : Finset (Fin 10)) :
      f '' ((s.erase j : Finset (Fin 10)) : Set (Fin 10)) = (f '' (s:Set (Fin 10)))\{f j} := by
    rw [Finset.coe_erase,Set.image_sdiff f.injective,Set.image_singleton]
  have hIc : I.ncard=5 := by
    rw [ncard_image_of_injective _ f.injective,Set.ncard_coe_finset]
    decide
  have hb : M.IsBase I := by
    apply hIn.isBase_of_eRk_ge (Set.toFinite I)
    rw [hIn.eRk_eq_encard]
    have HH : M.eRank≠⊤ := by rw [←eRk_ground]; exact finite_eRk _ _
    rw [←ENat.natCast_toNat HH,←ENat.natCast_toNat (finite_encard I),r]
    exact_mod_cast hIc.ge
  have hp : M.IsCircuit C := by
    apply (isCircuit_iff_minimal_not_indep hC).mpr
    refine ⟨fun h => spikeCircuit_dependent ((hrep spikeCircuit).mp h),?_⟩
    intro X hx hXC
    by_contra hne
    have hlt : X⊂C := hXC.ssubset_of_ne (fun h => hne h.ge)
    obtain ⟨x,hxC,hxX⟩ := Set.exists_of_ssubset hlt
    obtain ⟨j,hj,rfl⟩ := hxC
    have hi := (hrep (spikeCircuit.erase j)).mpr (spikeCircuit_erase_indep j hj)
    rw [hg] at hi
    exact hx (hi.subset (fun y hy=>⟨hXC hy,fun hyj=> hxX (hyj ▸ hy)⟩))
  have hs : I\{e}⊆C := by rw [←hg]; exact image_mono (by exact_mod_cast spikeUnitBasis_erase_le)
  have hc : C⊆(M ／ {e}).E := by
    rw [contract_ground]
    exact fun x hx=>⟨hC hx,fun H=> heC (H ▸ hx)⟩
  exact ⟨e,he,C,(circuit_iff_delete_of_disjoint (disjoint_singleton_right.mpr heC)).mp hp,
    (hb.spanning.contract {e}).superset hs hc⟩

#print axioms rank_five_spike_pivot
end KiwiLean.Speyer.Structure.Cells
