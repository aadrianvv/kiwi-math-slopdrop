module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveInvariant
public import KiwiLean.SpeyerP2bcSupport.P2bTopColoop

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem zRank_add_coloop_complement (D : Matroid E) {X : Set E} (hX : X⊆D.E)
    (hc : D.E\X⊆D.coloops) :
    zRank D D.E=zRank D X+zCard (D.E\X) := by
  obtain ⟨B,hB⟩ := D.exists_isBase
  have H := (coloop_reserve_base_iff D hX hc hB.subset_ground).mp hB
  have hb : (B∩X) ∪ (D.E\X)=B := by
    ext x; have P : x∈B → x∈D.E := fun h=>hB.subset_ground h
    have Q := @H.2 x
    simp only [mem_union,mem_inter_iff,mem_sdiff] at Q ⊢
    tauto
  have M := zCard_union (disjoint_sdiff_right.mono_left inter_subset_right :
    Disjoint (B∩X) (D.E\X))
  rw [hb] at M
  have K : zRank D X=zCard (B∩X) := by
    rw [←zRank_eq_zCard_of_basis H.1.isBasis_ground,restrict_ground_eq]
    simp only [zRank, D.restrict_eRk_eq Subset.rfl]
  rw [zRank_eq_zCard_of_basis hB.isBasis_ground,M,K]

theorem reserve_eq_of_Dilworth_coloops_and_tight {n m : ℕ} (M : Matroid E)
    (f : Fin (n+1) ↪ E) (hf : range f=M.E)
    {X : Set E} (hX : X⊆M.E) (g : Fin (m+1) ↪ E) (hg : range g=X)
    (hn : ∀ i∈M.E,M.IsNonloop i)
    (hxexp : zRank (diagonalDilworth M hn) X=2*zRank M X-1)
    (hc : M.E\X⊆(diagonalDilworth M hn).coloops)
    (ht : rankDeficit M X=rankDeficit M M.E) :
    rankTop (addFreePoint (M.comap f)) = rankTop (addFreePoint ((M ↾ X).comap g)) := by
  let D := diagonalDilworth M hn
  have A := zRank_add_coloop_complement D hX hc
  have C := zCard_union (disjoint_sdiff_right : Disjoint X (M.E\X))
  rw [union_comm,sdiff_union_of_subset hX] at C
  have Ho : 2*zRank M X-zCard X = 2*zRank M M.E-zCard M.E := ht
  change zRank D M.E=zRank D X+zCard (M.E\X) at A
  change zRank D X=2*zRank M X-1 at hxexp
  have hD : zRank D M.E=2*zRank M M.E-1 := by omega
  exact reserve_eq_of_Dilworth_coloops M f hf hX g hg hn hD hxexp hc

theorem reserve_tight_restrict_eq {n m : ℕ} (M : Matroid E)
    (f : Fin (n+1) ↪ E) (hf : range f=M.E)
    {X : Set E} (hX : X⊆M.E) (hx : X.Nonempty) (g : Fin (m+1) ↪ E) (hg : range g=X)
    (hn : ∀ i∈M.E,M.IsNonloop i)
    (hD : zRank (diagonalDilworth M hn) M.E=2*zRank M M.E-1)
    (ht : rankDeficit M X=rankDeficit M M.E) :
    rankTop (addFreePoint (M.comap f)) = rankTop (addFreePoint ((M ↾ X).comap g)) := by
  obtain ⟨hXexp,hCol⟩ := tight_reserve_coloops_of_expected M hX hx hn hD ht
  exact reserve_eq_of_Dilworth_coloops M f hf hX g hg hn hD hXexp hCol

#print axioms reserve_eq_of_Dilworth_coloops_and_tight
#print axioms reserve_tight_restrict_eq
end KiwiLean.Speyer.Structure.Cells
