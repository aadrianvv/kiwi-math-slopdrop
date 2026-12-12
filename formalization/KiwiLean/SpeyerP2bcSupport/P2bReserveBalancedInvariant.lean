module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveGroupingClose
public import KiwiLean.SpeyerP2bcSupport.P2bReserveCircuits

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem chart_nonzero_reserve_expected {n : ℕ} (M : Matroid E) (f : Fin (n+1) ↪ E)
    (hf : range f=M.E) (hn : ∀ i∈M.E,M.IsNonloop i)
    (hp : rankTop (addFreePoint (M.comap f)) ≠ 0) :
    zRank (diagonalDilworth M hn) M.E=2*zRank M M.E-1 := by
  let L := M.comap f
  have lg : L.E=univ := chart_ground M f hf
  have hL : ∀ i∈L.E, L.IsNonloop i :=
    fun i _=>(chart_nonloop M f i).mpr (hn (f i) (hf ▸ mem_range_self i))
  have Dg : (diagonalDilworth M hn).E=M.E := rfl
  have G := rankTop_free_requires_expected_dilworth L lg hL hp
  rw [zRank,zRank,eRk_ground,show L.E=(diagonalDilworth L hL).E from rfl,
    eRk_ground,chart_dilworth_eq_comap M f hf hn hL,chart_rank _ f (hf.trans Dg.symm),
    show L.eRank=M.eRank from chart_rank M f hf] at G
  change zRank (diagonalDilworth M hn) (diagonalDilworth M hn).E=2*zRank M M.E-1
  simpa only [zRank,eRk_ground] using G

theorem balanced_extension_reserve_eq {n m : ℕ} (M : Matroid E) (hm : CircuitConnected M)
    {F H : Set E} (hFn : F.Nonempty) (hFH : F⊆H) (hHE : H⊆M.E)
    (f : Fin (n+1) ↪ E) (hf : range f=H) (g : Fin (m+1) ↪ E) (hg : range g=F)
    (hNL : ∀ e∈(M ↾ H).E,(M ↾ H).IsNonloop e)
    (hBal : ∀ X ⊆ H\F,zCard X≤2*zRank ((M ↾ H) ／ F) X)
    (hBalEq : ∀ X ⊆ H\F,zCard X=2*zRank ((M ↾ H) ／ F) X →
      zRank ((M ↾ H) ／ F) X + zRank ((M ↾ H) ／ F) ((H\F)\X) =
        zRank ((M ↾ H) ／ F) (H\F))
    (hSpl : zRank (M ／ F) (H\F)+zRank (M ／ F) (M.E\H)=zRank (M ／ F) (M ／ F).E)
    (hTot : zCard (H\F)=2*zRank ((M ↾ H) ／ F) (H\F))
    (hp : rankTop (addFreePoint ((M ↾ F).comap g)) ≠ 0) :
    rankTop (addFreePoint ((M ↾ H).comap f)) = rankTop (addFreePoint ((M ↾ F).comap g)) := by
  let N := M ↾ H
  have rr : N ↾ F=M ↾ F := by exact restrict_restrict_eq M hFH
  have hNR : ∀ i∈(N ↾ F).E,(N ↾ F).IsNonloop i := by
    intro i hi
    have H' : i∈F := hi
    exact restrict_isNonloop_iff.mpr ⟨hNL i (hFH H'),H'⟩
  have rN : N.E=H := restrict_ground_eq
  have dR : zRank (N ↾ F) F=zRank N F := by simp only [zRank,N.restrict_eRk_eq Subset.rfl]
  have sub : F⊆N.E := rN.symm ▸ hFH
  rw [←rr] at hp ⊢
  have K := chart_nonzero_reserve_expected (N ↾ F) g hg hNR hp
  rw [restrict_ground_eq,dR,←diagonalDilworth_restrict N sub hNL hNR] at K
  have ex : zRank (diagonalDilworth N hNL) F=2*zRank N F-1 := by
    simpa only [zRank,(diagonalDilworth N hNL).restrict_eRk_eq Subset.rfl] using K
  have hCo : N.E\F⊆(diagonalDilworth N hNL).coloops := by
    intro i hi
    change (diagonalDilworth N hNL).IsColoop i
    exact (isColoop_iff_forall_notMem_isCircuit (M := diagonalDilworth N hNL) hi.1).mpr (by
      intro C HC hc
      exact hi.2 (balanced_extension_dilworth_circuit_internal M hm hFn hFH hHE hNL hBal hBalEq hSpl HC hc))
  have hSum := zRank_contract_add N sub (Subset.rfl : N.E\F⊆N.E\F)
  rw [sdiff_union_of_subset sub,rN] at hSum
  have C' := zCard_union (disjoint_sdiff_right : Disjoint F (H\F))
  rw [union_comm,sdiff_union_of_subset hFH] at C'
  have ht : rankDeficit N F=rankDeficit N N.E := by
    change 2*zRank N F-zCard F=2*zRank N N.E-zCard N.E
    rw [rN]
    change zRank (N ／ F) (H\F)+zRank N F=zRank N H at hSum
    change zCard (H\F)=2*zRank (N ／ F) (H\F) at hTot
    omega
  exact reserve_eq_of_Dilworth_coloops_and_tight N f hf sub g hg hNL ex hCo ht

#print axioms balanced_extension_reserve_eq
end KiwiLean.Speyer.Structure.Cells
