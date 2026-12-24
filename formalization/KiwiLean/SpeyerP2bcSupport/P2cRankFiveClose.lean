module

public import KiwiLean.SpeyerP2bcSupport.P2cFourCircuitTwoClasses
public import KiwiLean.SpeyerP2bcSupport.P2cRankFiveSetup

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

set_option maxHeartbeats 1500000 in
/-- An elementary weaker substitute for the rank-five circumference
classification, sufficient for the cubic proof. -/
theorem rank_five_long_circuit (M : Matroid E) (hm : CircuitConnected M)
    (h2 : ∀ A B, ¬ProperTwoSeparation M A B) (hN : 4≤ M.E.ncard)
    (hr : 5≤ M.eRank.toNat) :
    ∃ C, M.IsCircuit C ∧ 5≤ C.ncard := by
  by_contra! h
  obtain ⟨C,hC,hMax⟩ := finite_matroid_longest_circuit M hm (by omega)
  have hc4 : C.ncard≤4 := by have H := h C hC; omega
  let P := M ／ C
  have hShort (J : Set E) (hJ : P.IsCircuit J) : J.ncard≤2 :=
    longest_short_circuit_contract_bound M hm hC hMax (by omega) hJ
  obtain ⟨x,y,hxy,hIP⟩ := contraction_has_indep_pair M hC hr hc4
  have nx : P.IsNonloop x := indep_singleton.mp (hIP.subset (singleton_subset_iff.mpr (by simp)))
  have ny : P.IsNonloop y := indep_singleton.mp (hIP.subset (singleton_subset_iff.mpr (by simp)))
  have four := longest_short_circuit_has_four M hm hC hMax hc4 nx
  let A := P.closure {x}\P.loops
  let B := P.closure {y}\P.loops
  have hmR := (rankConnected_iff_circuitConnected M).mpr hm
  have hclean : cleanGround M := fun i hi => connected_nonloop_and_noncoloop M hm (by omega) hi
  have rA := (short_contraction_parallel_class_rank M hC.subset_ground (by omega) hmR hclean h2 hShort nx).1
  have rB := (short_contraction_parallel_class_rank M hC.subset_ground (by omega) hmR hclean h2 hShort ny).1
  have hA : A⊆M.E\C := sdiff_subset.trans (P.closure_subset_ground _)
  have hB : B⊆M.E\C := sdiff_subset.trans (P.closure_subset_ground _)
  obtain ⟨d,e,f,hde,_,_,hDEF,iDEF⟩ := indep_triple_in_rank_ge_three M (hA.trans sdiff_subset) rA
  let D : Set E := {d,e}
  have dA : D⊆A := (show D⊆({d,e,f}:Set E) from by simp [D,insert_subset_iff]).trans hDEF
  have dI : M.Indep D := iDEF.subset (show D⊆({d,e,f}:Set E) from by simp [D,insert_subset_iff])
  have d2 : D.ncard=2 := ncard_pair hde
  obtain ⟨a,b,c,hab,hac,hbc,hUB,hUI⟩ := indep_triple_in_rank_ge_three M (hB.trans sdiff_subset) rB
  let U : Set E := {a,b,c}
  have ca : Disjoint C D := (subset_sdiff.mp (dA.trans hA)).2.symm
  have cb : Disjoint C U := (subset_sdiff.mp (hUB.trans hB)).2.symm
  have hNX (i : E) (hi : i∈A) : P.IsNonloop i :=
    (isNonloop_iff_notMem_loops (hA hi)).mpr hi.2
  have hNY (i : E) (hi : i∈B) : P.IsNonloop i :=
    (isNonloop_iff_notMem_loops (hB hi)).mpr hi.2
  have cA (i : E) (hi : i∈A) : P.closure {i}=P.closure {x} :=
    (hNX i hi).closure_eq_of_mem_closure hi.1
  have cB (i : E) (hi : i∈B) : P.closure {i}=P.closure {y} :=
    (hNY i hi).closure_eq_of_mem_closure hi.1
  have neq : P.closure {x}≠P.closure {y} :=
    fun h => ((nx.closure_eq_closure_iff_isCircuit_of_ne hxy).mp h).not_indep hIP
  have nA (i : E) (hi : i∈A) : i∉P.closure {y} :=
    fun h=> neq ((cA i hi).symm.trans ((hNX i hi).closure_eq_of_mem_closure h))
  have hdU : Disjoint D U :=
    disjoint_left.mpr (fun i hi hj=> nA i (dA hi) (hUB hj).1)
  have hDP : P.IsCircuit D := (hNX d (dA (by simp [D]))).closure_eq_closure_iff_isCircuit_of_ne hde |>.mp
    ((cA d (dA (by simp [D]))).trans (cA e (dA (by simp [D]))).symm)
  obtain ⟨tt⟩ := exists_fourPairType hC hDP (fun h=> h.not_indep dI) hMax four d2
  have tp (i : E) (hi : i∈U) (j : E) (hj : j∈U) (hij : i≠j) :
      Nonempty (FourPairType M C ({i,j}:Set E)) := by
    have H := (hNY i (hUB hi)).closure_eq_closure_iff_isCircuit_of_ne hij |>.mp
      ((cB i (hUB hi)).trans (cB j (hUB hj)).symm)
    exact exists_fourPairType hC H (no_two_circuit_in_three_connected M hm h2 hN (ncard_pair hij)) hMax four (ncard_pair hij)
  have caa : P.closure {a}=P.closure {y} := cB a (hUB (by simp))
  exact four_circuit_two_classes_contradiction M tt hC four d2 ca dI hMax hShort
    (fun z hz=> hNX z (dA hz)) hab hac hbc hUI cb hdU (fun z hz=> hNY z (hUB hz))
    (by rw [caa]; exact fun z hz=>(hUB hz).1) (by rw [caa]; exact fun z hz=> nA z (dA hz)) tp

#print axioms rank_five_long_circuit
end KiwiLean.Speyer.Structure.Cells
