module

public import KiwiLean.SpeyerP2bcSupport.P2cRankFiveClose
public import KiwiLean.SpeyerP2bcSupport.P2cFiveCircuitSplit

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

structure ElevenCircuitPattern (M : Matroid E) where
  C : Set E
  A : Set E
  B : Set E
  Ccir : M.IsCircuit C
  Ccard : C.ncard=5
  Aind : M.Indep A
  Bind : M.Indep B
  Acard : A.ncard=3
  Bcard : B.ncard=3
  CA : Disjoint C A
  CB : Disjoint C B
  AB : Disjoint A B
  Arank : zRank M (C∪A)=5
  Brank : zRank M (C∪B)=5
  cross : ∀ i∈A,∀ j∈B,zRank M (C∪{i,j})=6
  pairSplit : ∀ S, S⊆A ∨ S⊆B → S.ncard=2 →
    ∃ T⊆C,T.ncard=2 ∧ M.IsCircuit (S∪T) ∧ M.IsCircuit (S∪(C\T))

theorem rank_six_short_circuit_eleven_reduction (M : Matroid E) (hm : CircuitConnected M)
    (h2 : ∀ A B, ¬ProperTwoSeparation M A B) (hN : 4≤ M.E.ncard)
    (hr : M.eRank.toNat=6) (hMax : ∀ C,M.IsCircuit C → C.ncard≤5) :
    Nonempty (ElevenCircuitPattern M) := by
  obtain ⟨C,hC,h⟩ := rank_five_long_circuit M hm h2 hN (by omega)
  have hc : C.ncard=5 := le_antisymm (hMax _ hC) h
  have maxC : ∀ J,M.IsCircuit J→J.ncard≤ C.ncard := by simpa only [hc] using hMax
  let P := M ／ C
  have pg : P.E=M.E\C := rfl
  have rC := circuit_zRank_add_one hC
  rw [zCard_ncard,hc] at rC
  have rM : zRank M M.E=6 := by simp [zRank,eRk_ground,hr]
  have rP := zRank_contract_add M hC.subset_ground (hX:=(show P.E⊆M.E\C from pg.subset))
  rw [pg,sdiff_union_of_subset hC.subset_ground] at rP
  change zRank P P.E+zRank M C=zRank M M.E at rP
  have pRank : zRank P P.E=2 := by omega
  obtain ⟨I,hI⟩ := P.exists_isBase
  have iCard := zRank_eq_zCard_of_basis hI.isBasis_ground
  have hI₂ : 1< I.ncard := by rw [zCard_ncard] at iCard; omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_ncard_iff_nontrivial.mp hI₂
  have pairI : P.Indep {x,y} := hI.indep.subset (pair_subset hx hy)
  have nx : P.IsNonloop x := indep_singleton.mp (pairI.subset (singleton_subset_iff.mpr (by simp)))
  have ny : P.IsNonloop y := indep_singleton.mp (pairI.subset (singleton_subset_iff.mpr (by simp)))
  have hShort (J : Set E) (hJ : P.IsCircuit J) : J.ncard≤2 :=
    longest_short_circuit_contract_bound M hm hC maxC (by omega) hJ
  let U := P.closure {x}\P.loops
  let V := P.closure {y}\P.loops
  have hclean : cleanGround M := fun i hi => connected_nonloop_and_noncoloop M hm (by omega) hi
  have hmR := (rankConnected_iff_circuitConnected M).mpr hm
  have rU := (short_contraction_parallel_class_rank M hC.subset_ground (by omega) hmR hclean h2 hShort nx).1
  have rV := (short_contraction_parallel_class_rank M hC.subset_ground (by omega) hmR hclean h2 hShort ny).1
  have hU : U⊆P.E := sdiff_subset.trans (P.closure_subset_ground _)
  have hV : V⊆P.E := sdiff_subset.trans (P.closure_subset_ground _)
  have ur1 := (short_circuits_parallel_cut P hShort nx).1
  have vr1 := (short_circuits_parallel_cut P hShort ny).1
  obtain ⟨a,b,c,hab,hac,hbc,hA,hAi⟩ := indep_triple_in_rank_ge_three M (hU.trans (pg ▸ sdiff_subset)) rU
  obtain ⟨d,e,f,hde,hdf,hef,hB,hBi⟩ := indep_triple_in_rank_ge_three M (hV.trans (pg ▸ sdiff_subset)) rV
  let A : Set E := {a,b,c}
  let B : Set E := {d,e,f}
  have ca : A.ncard=3 := by rw [show A=insert a ({b,c}:Set E) from rfl,ncard_insert_of_notMem (by simp [hab,hac]),ncard_pair hbc]
  have cb : B.ncard=3 := by rw [show B=insert d ({e,f}:Set E) from rfl,ncard_insert_of_notMem (by simp [hde,hdf]),ncard_pair hef]
  have al : A⊆P.E := hA.trans hU
  have bl : B⊆P.E := hB.trans hV
  have nU (i : E) (hi : i∈U) : P.IsNonloop i := (isNonloop_iff_notMem_loops (hU hi)).mpr hi.2
  have nV (i : E) (hi : i∈V) : P.IsNonloop i := (isNonloop_iff_notMem_loops (hV hi)).mpr hi.2
  have cU (i : E) (hi : i∈U) : P.closure {i}=P.closure {x} := (nU i hi).closure_eq_of_mem_closure hi.1
  have cV (i : E) (hi : i∈V) : P.closure {i}=P.closure {y} := (nV i hi).closure_eq_of_mem_closure hi.1
  have clNe : P.closure {x}≠P.closure {y} :=
    fun h=>((nx.closure_eq_closure_iff_isCircuit_of_ne hxy).mp h).not_indep pairI
  have dv : Disjoint U V := Set.disjoint_left.mpr fun i hi hj=> clNe ((cU i hi).symm.trans (cV i hj))
  have pA : zRank P A=1 := by
    have H : zRank P A≤ zRank P U := zRank_mono P hA
    have h₀ : a∈A := by simp [A]
    have K := zRank_mono P (singleton_subset_iff.mpr h₀)
    rw [show zRank P ({a}:Set E)=1 by simp [zRank,(nU a (hA h₀)).eRk_eq]] at K
    change zRank P U=1 at ur1
    omega
  have pB : zRank P B=1 := by
    have H : zRank P B≤ zRank P V := zRank_mono P hB
    have h₀ : d∈B := by simp [B]
    have K := zRank_mono P (singleton_subset_iff.mpr h₀)
    rw [show zRank P ({d}:Set E)=1 by simp [zRank,(nV d (hB h₀)).eRk_eq]] at K
    change zRank P V=1 at vr1
    omega
  have rankA := zRank_contract_add M hC.subset_ground (hX:=(pg ▸ al : A⊆M.E\C))
  have rankB := zRank_contract_add M hC.subset_ground (hX:=(pg ▸ bl : B⊆M.E\C))
  rw [union_comm A C,←show P=M ／ C from rfl,pA] at rankA
  rw [union_comm B C,←show P=M ／ C from rfl,pB] at rankB
  refine ⟨⟨C,A,B,hC,hc,hAi,hBi,ca,cb,(subset_sdiff.mp (pg ▸ al : A⊆M.E\C)).2.symm,
    (subset_sdiff.mp (pg ▸ bl : B⊆M.E\C)).2.symm,dv.mono hA hB,by omega,by omega,?_,?_⟩⟩
  · intro i hi j hj
    have hiN := nU i (hA hi)
    have hjN := nV j (hB hj)
    have ne : i≠j := fun h=> disjoint_left.mp dv (hA hi) (h.symm ▸ hB hj)
    have hiI : P.Indep {i,j} := by
      by_contra hn
      obtain ⟨Z,hZ,zC⟩ := ((not_indep_iff (pair_subset hiN.mem_ground hjN.mem_ground)).mp hn).exists_isCircuit_subset
      have z₁ : 2≤ Z.ncard := by
        cases lt_or_ge Z.ncard 2 with
        | inr h => exact h
        | inl h =>
          obtain ⟨k,hk⟩ := zC.nonempty
          have eq := Set.eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hk) (by rw [ncard_singleton]; omega)
          have hK : k=i ∨ k=j := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hZ hk
          have kn : P.IsNonloop k := hK.elim (fun h=> h.symm ▸ hiN) (fun h=> h.symm ▸ hjN)
          exact False.elim ((eq ▸ kn.indep).not_dep zC.dep)
      have eq := Set.eq_of_subset_of_ncard_le hZ (by rw [ncard_pair ne]; exact z₁)
      exact clNe ((cU i (hA hi)).symm.trans (((hiN.closure_eq_closure_iff_isCircuit_of_ne ne).mpr (eq ▸ zC)).trans (cV j (hB hj))))
    have hp := zRank_eq_zCard_of_basis hiI.isBasis_self
    rw [zCard_ncard,ncard_pair ne] at hp
    have H := zRank_contract_add M hC.subset_ground
      (hX:=(pg ▸ hiI.subset_ground : ({i,j}:Set E)⊆M.E\C))
    rw [union_comm ({i,j}:Set E) C,←show P=M ／ C from rfl,hp] at H
    omega
  · intro S hS s2
    have general {W L : Set E} (hWL : W⊆L) (hSL : S⊆W)
        (hn : ∀ i∈L,P.IsNonloop i)
        (hSame : ∀ i∈L,∀ j∈L,P.closure {i}=P.closure {j})
        (hW : M.Indep W) :
        ∃ T⊆C,T.ncard=2 ∧ M.IsCircuit (S∪T) ∧ M.IsCircuit (S∪(C\T)) := by
      obtain ⟨i,hi,j,hj,hij⟩ := one_lt_ncard_iff_nontrivial.mp (show 1< S.ncard by omega)
      have hl := hSL.trans hWL
      have eq := Set.eq_of_subset_of_ncard_le (pair_subset hi hj) (by rw [ncard_pair hij,s2])
      have circ : P.IsCircuit S := eq ▸ (((hn i (hl hi)).closure_eq_closure_iff_isCircuit_of_ne hij).mp (hSame i (hl hi) j (hl hj)))
      obtain ⟨T,T',hdisj,hCov,hT,_,h₁,h₂,_⟩ := five_circuit_crossing_split M hC circ
        (fun h=> h.not_indep (hW.subset hSL)) maxC hc s2
      have eq' : C\T=T' := by rw [←hCov,union_sdiff_cancel_left hdisj.inter_eq.subset]
      exact ⟨T,(hCov ▸ subset_union_left : T⊆C),hT,h₁,eq'.symm ▸ h₂⟩
    rcases hS with ha|hb
    · exact general hA ha nU (fun i hi j hj=>(cU i hi).trans (cU j hj).symm) hAi
    · exact general hB hb nV (fun i hi j hj=>(cV i hi).trans (cV j hj).symm) hBi

#print axioms rank_six_short_circuit_eleven_reduction
end KiwiLean.Speyer.Structure.Cells
