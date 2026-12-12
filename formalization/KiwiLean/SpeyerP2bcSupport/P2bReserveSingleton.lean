module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveActivityTransport
public import KiwiLean.SpeyerP2bcSupport.P2bBalancedTop

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

theorem reserve_activity_fin_singleton (M : Matroid (Fin 1)) (hg : M.E=univ)
    (hN : ∀ i∈M.E,M.IsNonloop i) (w : Set (Fin 1)→ℝ) :
    rankTop (addFreePoint M) = Nat.card (oneSideBases M (diagonalDilworth M hN) w false) := by
  let D := diagonalDilworth M hN
  let N := addFreePoint M
  have H (i : Fin 1) : M.IsNonloop i := hN i (hg ▸ mem_univ i)
  have xu : ({0} : Set (Fin 1))=univ := by ext i; have h : i=0 := Subsingleton.elim _ _; simp [h]
  have r : M.eRank=1 := by rw [←eRk_ground,hg,←xu,(H 0).eRk_eq]
  have g : N.E=univ := addFreePoint_ground M hg
  have nr : N.eRank=1 := (addFreePoint_rank_eq M hg).trans r
  have hc : CircuitConnected N := addFreePoint_connected hg H
  have hcard : 1<N.E.ncard := by simp [g]
  have clean : cleanGround N := fun i hi=>connected_nonloop_and_noncoloop N hc hcard hi
  have bal : 0+2=2*N.eRank.toNat := by rw [nr]; decide
  have top : rankTop N=1 := by
    rw [rankTop_balanced_connected_fin N g hc clean bal]
    apply ite_eq_left
    intro X hX hn
    obtain ⟨i,hi⟩ := hn
    have H₁ : X.ncard<2 := by
      have ha := ncard_lt_ncard hX
      simpa [g] using ha
    have H₂ : 1≤zRank N X := by
      have e : zRank N ({i} : Set (Fin 2))=1 := by simp [zRank,(clean i (hX.subset hi)).1.eRk_eq]
      simpa only [e] using zRank_mono N (singleton_subset_iff.mpr hi)
    omega
  have ncard : Nat.card (oneSideBases M D w false)=1 := by
    have G : D.E=univ := hg
    have B : D.IsBase univ := by
      have ind : D.Indep ({0} : Set (Fin 1)) := by
        apply (diagonalDilworth_indep M hN _).mpr
        refine ⟨hg ▸ subset_univ _,fun X hx hn=>?_⟩
        have E : X=({0} : Set (Fin 1)) := by
          obtain ⟨i,hi⟩ := hn
          refine hx.antisymm (singleton_subset_iff.mpr ?_)
          rwa [Subsingleton.elim (0 : Fin 1) i]
        rw [E]
        simp [zRank,zCard,(H 0).eRk_eq]
      rw [xu] at ind
      rw [←isBasis_ground_iff,G]
      exact ind.isBasis_self
    have K : ActivityOneSide M D w false univ := ⟨B,fun _ e=>False.elim (e.2 (mem_univ _))⟩
    let J := oneSideBases M D w false
    have U (j : J) : j.val=univ := j.2.1.eq_of_subset_indep B.indep (subset_univ _)
    let e : J ≃ Fin 1 := ⟨fun _=>0,fun _=>⟨univ,K⟩,fun j=>Subtype.ext (U j).symm,
      fun i=>Subsingleton.elim _ i⟩
    exact (Nat.card_congr e).trans (Nat.card_fin 1)
  rw [ncard]
  simpa using top

#print axioms reserve_activity_fin_singleton
end KiwiLean.Speyer.Structure.Cells
