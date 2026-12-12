module

public import KiwiLean.SpeyerP2bcSupport.P2cTutteLineClasses

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical ENat

variable {E : Type} [Fintype E]

theorem rank_one_disjoint_of_union_two (P : Matroid E) {X Y : Set E}
    (hn : ∀ i∈X∪Y,P.IsNonloop i) (hx : zRank P X=1) (hy : zRank P Y=1)
    (hU : 2≤ zRank P (X∪Y)) : Disjoint X Y := by
  by_contra h
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff_nonempty_inter.mp h
  have E₀ : zRank P ({i}:Set E)=1 := by simp [zRank,(hn i (Or.inl hi)).eRk_eq]
  have hI := zRank_mono P (singleton_subset_iff.mpr (show i∈X∩Y from ⟨hi,hj⟩))
  have hs := zRank_submod P X Y
  omega

theorem crossing_contraction_circuit_bound (M : Matroid E) {C D : Set E}
    (hC : M.IsCircuit C) (hD : (M ／ C).IsCircuit D) (hn : ¬M.IsCircuit D)
    (hMax : ∀ K, M.IsCircuit K → K.ncard ≤ C.ncard) :
    2*D.ncard≤ C.ncard := by
  let N := M ↾ (C∪D)
  let P := N✶
  have hc := (crossing_contraction_tutte_line M hC hD hn)
  change CircuitConnected N ∧ P.eRank.toNat=2 at hc
  have hG : N.E=C∪D := restrict_ground_eq
  have hPG : P.E=C∪D := hG
  have hCD : Disjoint C D := by
    have H := hD.subset_ground
    rw [contract_ground] at H
    exact (subset_sdiff.mp H).2.symm
  have hDE : N.E\C=D := by rw [hG,union_sdiff_cancel_left hCD.inter_eq.subset]
  have hC' : N.IsCircuit C := hC.isCircuit_restrict_of_subset subset_union_left
  have H := circuit_complement_rank_one_of_corank_two N hc.2 hC'
  rw [hDE] at H
  change zRank P D=1 ∧ ∀ x∈C, zRank P (insert x D)=2 at H
  have hR : zRank P P.E=2 := by rw [zRank,eRk_ground,hc.2]; rfl
  have hC0 := hC.nonempty
  have hD0 := hD.nonempty
  have hPC : RankIsConnected P := (rankConnected_dual_iff N).mpr ((rankConnected_iff_circuitConnected N).mpr hc.1)
  have hc2 : 2≤ zRank P C := by
    have hs := zRank_submod P C D
    rw [hCD.inter_eq,KiwiLean.Speyer.Penultimate.zRank_empty,zero_add,←hPG,H.1,hR] at hs
    by_contra! h
    apply hPC C D
    exact ⟨hC0,hD0,hCD,hPG.symm,by omega⟩
  have cs : C⊆P.E := hPG ▸ subset_union_left
  obtain ⟨I,hI⟩ := P.exists_isBasis C cs
  have hIc := zRank_eq_zCard_of_basis hI
  have sz : 1< I.ncard := by rw [zCard_ncard] at hIc; omega
  have hnI : I.Nontrivial := one_lt_ncard_iff_nontrivial.mp sz
  obtain ⟨x,hx,y,hy,hxy⟩ := hnI
  have hxyI : P.Indep ({x,y}:Set E) := hI.indep.subset (pair_subset hx hy)
  have hPN : ∀ i∈P.E,P.IsNonloop i := by
    have hs : 1< P.E.ncard := by
      have Q := ncard_le_ncard (hI.subset.trans cs)
      omega
    exact fun i hi => (connected_nonloop_and_noncoloop P ((rankConnected_iff_circuitConnected P).mp hPC) hs hi).1
  let A := P.closure {x}
  let B := P.closure {y}
  have hA : A⊆P.E := P.closure_subset_ground _
  have hB : B⊆P.E := P.closure_subset_ground _
  have nx := hPN x (cs (hI.subset hx))
  have ny := hPN y (cs (hI.subset hy))
  have xa : x∈A := P.mem_closure_of_mem (by simp) (singleton_subset_iff.mpr nx.mem_ground)
  have yb : y∈B := P.mem_closure_of_mem (by simp) (singleton_subset_iff.mpr ny.mem_ground)
  have rankA : zRank P A=1 := by simp [A,zRank,nx.eRk_eq]
  have rankB : zRank P B=1 := by simp [B,zRank,ny.eRk_eq]
  have Q (K L : Set E) (hk : K⊆P.E) (hl : L⊆P.E)
      (rk : zRank P K=1) (rl : zRank P L=1) (rU : 2≤ zRank P (K∪L)) : Disjoint K L :=
    rank_one_disjoint_of_union_two P (fun i hi=> hPN i (union_subset hk hl hi)) rk rl rU
  have cD : D⊆P.E := hPG ▸ subset_union_right
  have hDA : Disjoint D A := by
    apply Q D A cD hA H.1 rankA
    have hm := zRank_mono P (insert_subset (Or.inr xa) (subset_union_left : D⊆D∪A))
    rw [H.2 x (hI.subset hx)] at hm
    exact hm
  have hDB : Disjoint D B := by
    apply Q D B cD hB H.1 rankB
    have hm := zRank_mono P (insert_subset (Or.inr yb) (subset_union_left : D⊆D∪B))
    rw [H.2 y (hI.subset hy)] at hm
    exact hm
  have hAB : Disjoint A B := by
    apply Q A B hA hB rankA rankB
    have hm := indep_card_le_rank hxyI (pair_subset (show x∈A∪B from Or.inl xa) (Or.inr yb))
    simpa [zCard_ncard,ncard_pair hxy] using hm
  have hAC : A⊆C := by
    intro i hi
    rcases (hPG ▸ hA hi : i∈C∪D) with h|h
    · exact h
    · exact (disjoint_left.mp hDA h hi).elim
  have hBC : B⊆C := by
    intro i hi
    rcases (hPG ▸ hB hi : i∈C∪D) with h|h
    · exact h
    · exact (disjoint_left.mp hDB h hi).elim
  have hA' := rank_one_closure_complement_circuit N hc.2 nx
  have hB' := rank_one_closure_complement_circuit N hc.2 ny
  have sub : C∪D⊆M.E := union_subset hC.subset_ground (hD.subset_ground.trans (by rw [contract_ground]; exact sdiff_subset))
  have amax := hMax _ ((restrict_isCircuit_iff sub).mp hA').1
  have bmax := hMax _ ((restrict_isCircuit_iff sub).mp hB').1
  have sa : (N.E\A).ncard + A.ncard=N.E.ncard := by
    rw [←ncard_union_eq disjoint_sdiff_left,sdiff_union_of_subset (show A⊆N.E from hA)]
  have sb : (N.E\B).ncard + B.ncard=N.E.ncard := by
    rw [←ncard_union_eq disjoint_sdiff_left,sdiff_union_of_subset (show B⊆N.E from hB)]
  change (N.E\A).ncard≤ C.ncard at amax
  change (N.E\B).ncard≤ C.ncard at bmax
  have hcD : N.E.ncard=C.ncard+D.ncard := by rw [hG,ncard_union_eq hCD]
  have hsum := ncard_le_ncard (union_subset hAC hBC)
  rw [ncard_union_eq hAB] at hsum
  omega

#print axioms crossing_contraction_circuit_bound
end KiwiLean.Speyer.Structure.Cells
