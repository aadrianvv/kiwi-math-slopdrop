module

public import KiwiLean.SpeyerP2bcSupport.P2cContractionClassRank

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical ENat

variable {E : Type} [Fintype E]

theorem five_circuit_crossing_split (M : Matroid E) {C D : Set E}
    (hC : M.IsCircuit C) (hD : (M ／ C).IsCircuit D) (hn : ¬M.IsCircuit D)
    (hMax : ∀ K, M.IsCircuit K → K.ncard ≤ C.ncard)
    (hc5 : C.ncard=5) (hd2 : D.ncard=2) :
    ∃ A B, Disjoint A B ∧ A∪B=C ∧ A.ncard=2 ∧ B.ncard=3 ∧
      M.IsCircuit (D∪A) ∧ M.IsCircuit (D∪B) ∧
      (∀ J, M.IsCircuit J→J⊆C∪D→J=C ∨ J=D∪A ∨ J=D∪B) := by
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
  have lowerA : 2≤ A.ncard := by omega
  have lowerB : 2≤ B.ncard := by omega
  have hU : A∪B=C := by
    refine subset_antisymm (union_subset hAC hBC) ?_
    intro z hz
    by_contra hn
    let V := P.closure {z}
    have zz := hPN z (cs hz)
    have zV : z∈V := P.mem_closure_self _ zz.mem_ground
    have Vsub : V⊆P.E := P.closure_subset_ground _
    have rankV : zRank P V=1 := by simp [V,zRank,zz.eRk_eq]
    have C₁ := rank_one_closure_complement_circuit N hc.2 zz
    have cmax := hMax _ ((restrict_isCircuit_iff sub).mp C₁).1
    have sv : (N.E\V).ncard + V.ncard=N.E.ncard := by
      rw [←ncard_union_eq disjoint_sdiff_left,sdiff_union_of_subset (show V⊆N.E from Vsub)]
    change (N.E\V).ncard≤ C.ncard at cmax
    have hV2 : 2≤ V.ncard := by omega
    have hVD : Disjoint D V := by
      apply Q D V cD Vsub H.1 rankV
      have hh := zRank_mono P (insert_subset (Or.inr zV) (subset_union_left : D⊆D∪V))
      rw [H.2 z hz] at hh
      exact hh
    have upper (t : E) (W : Set E) (hw : W=P.closure {t}) (hr : zRank P W=1)
        (hs : W⊆P.E) (hzW : z∉W) : Disjoint W V := by
      apply Q W V hs Vsub hr rankV
      have rr := eRk_insert_eq_add_one (M:=P) (X:=W) ⟨zz.mem_ground,by rw [hw,Matroid.closure_closure]; exact hw ▸ hzW⟩
      have hR : zRank P (insert z W)=2 := by
        unfold zRank
        rw [rr,ENat.toNat_add (finite_eRk _ _) (by simp : (1:ℕ∞)≠⊤),ENat.toNat_one]
        change zRank P W+1=2
        omega
      have h := zRank_mono P (insert_subset (Or.inr zV) (subset_union_left : W⊆W∪V))
      rwa [hR] at h
    have dAV : Disjoint A V := upper x A rfl rankA hA (fun h=> hn (Or.inl h))
    have dBV : Disjoint B V := upper y B rfl rankB hB (fun h=> hn (Or.inr h))
    have vc : V⊆C := by
      intro i hi
      have H : i∈C∪D := hPG ▸ Vsub hi
      exact H.resolve_right (fun h=> disjoint_left.mp hVD h hi)
    have hm := ncard_le_ncard (union_subset (union_subset hAC hBC) vc)
    rw [ncard_union_eq (disjoint_union_left.mpr ⟨dAV,dBV⟩),ncard_union_eq hAB] at hm
    omega
  have sumAB : A.ncard+B.ncard=5 := by rw [←ncard_union_eq hAB,hU,hc5]
  have details : (A.ncard=2∧B.ncard=3) ∨ (B.ncard=2∧A.ncard=3) := by omega
  have EA : N.E\A=D∪B := by
    rw [hG,←hU,union_assoc,union_comm B D]
    rw [union_sdiff_cancel_left (disjoint_union_right.mpr ⟨hDA.symm,hAB⟩).inter_eq.subset]
  have EB : N.E\B=D∪A := by
    rw [hG,←hU,union_comm A B,union_assoc,union_comm A D]
    rw [union_sdiff_cancel_left (disjoint_union_right.mpr ⟨hDB.symm,hAB.symm⟩).inter_eq.subset]
  change N.IsCircuit (N.E\A) at hA'
  change N.IsCircuit (N.E\B) at hB'
  rw [EA] at hA'
  rw [EB] at hB'
  have R₀ : A∪B∪D=N.E := by rw [hU,hG]
  have exhaustive : ∀ J, M.IsCircuit J→J⊆C∪D→J=C ∨ J=D∪A ∨ J=D∪B := by
    intro J hJ hJS
    have hJN : N.IsCircuit J := hJ.isCircuit_restrict_of_subset hJS
    have hJR := (circuit_complement_rank_one_of_corank_two N hc.2 hJN).1
    let L := N.E\J
    change zRank P L=1 at hJR
    have ln : L.Nonempty := by
      by_contra q
      have H := not_nonempty_iff_eq_empty.mp q
      rw [H,KiwiLean.Speyer.Penultimate.zRank_empty] at hJR
      contradiction
    obtain ⟨u,hu⟩ := ln
    have hsub : L⊆P.E := sdiff_subset
    have hu' : u∈A∪B∪D := by rw [R₀]; exact hu.1
    have demand (Z : Set E) (hz : Z⊆P.E) (zr : zRank P Z=1) (huZ : u∈Z) :
        zRank P (L∪Z)=1 := by
      have q := zRank_submod P L Z
      have lo := zRank_mono P (singleton_subset_iff.mpr (show u∈L∩Z from ⟨hu,huZ⟩))
      have low := zRank_mono P (subset_union_left : L⊆L∪Z)
      have one : zRank P ({u}:Set E)=1 := by simp [zRank,(hPN u (hz huZ)).eRk_eq]
      omega
    have nonemptyA : A.Nonempty := ⟨x,xa⟩
    have nonemptyB : B.Nonempty := ⟨y,yb⟩
    have only (Z : Set E) (hz : Z⊆N.E) (ht : zRank P (L∪Z)=1)
        (hz' : N.IsCircuit (N.E\Z)) : J=N.E\Z := by
      have H' := (circuit_complement_rank_one_of_corank_two N hc.2 hJN).2
      have hLZ : Z⊆L := by
        intro v hv
        refine ⟨hz hv,?_⟩
        intro hvJ
        have hh := zRank_mono P (insert_subset (Or.inr hv) (subset_union_left : L⊆L∪Z))
        rw [H' v hvJ,ht] at hh
        omega
      apply hJ.eq_of_subset_isCircuit ((restrict_isCircuit_iff sub).mp hz').1
      have hh := sdiff_subset_sdiff_right (s:=N.E) hLZ
      rwa [sdiff_sdiff_cancel_left (show J⊆N.E from hJN.subset_ground)] at hh
    rcases hu' with (huA|huB)|huD
    · have H' := only A hA (demand A hA rankA huA) (EA.symm ▸ hA')
      rw [EA] at H'
      exact Or.inr (Or.inr H')
    · have H' := only B hB (demand B hB rankB huB) (EB.symm ▸ hB')
      rw [EB] at H'
      exact Or.inr (Or.inl H')
    · have eD : N.E\D=C := by rw [hG,union_sdiff_cancel_right hCD.inter_eq.subset]
      have H' := only D cD (demand D cD H.1 huD) (eD.symm ▸ hC')
      rw [eD] at H'
      exact Or.inl H'
  rcases details with ⟨hA₂,hB₃⟩|⟨hB₂,hA₃⟩
  · exact ⟨A,B,hAB,hU,hA₂,hB₃,((restrict_isCircuit_iff sub).mp hB').1,
      ((restrict_isCircuit_iff sub).mp hA').1,exhaustive⟩
  · refine ⟨B,A,hAB.symm,(union_comm _ _).trans hU,hB₂,hA₃,((restrict_isCircuit_iff sub).mp hA').1,
      ((restrict_isCircuit_iff sub).mp hB').1,?_⟩
    intro J hJ hJs
    rcases exhaustive J hJ hJs with q|q|q
    · exact Or.inl q
    · exact Or.inr (Or.inr q)
    · exact Or.inr (Or.inl q)

#print axioms five_circuit_crossing_split
end KiwiLean.Speyer.Structure.Cells
