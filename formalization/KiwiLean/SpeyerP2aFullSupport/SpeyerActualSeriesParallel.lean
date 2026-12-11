module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSeriesChartReduction
public import KiwiLean.SpeyerP2aFullSupport.SpeyerJointChart
public import KiwiLean.SpeyerP2aFullSupport.SpeyerConnectedMinorExact

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped Classical
variable {E : Type*} [Finite E]

theorem finite_set_chart (A : Set E) :
    ∃ a : Fin A.ncard → E, Function.Injective a ∧ range a = A := by
  let _ : Fintype A := Fintype.ofFinite A
  let e : A ≃ Fin A.ncard := Fintype.equivFinOfCardEq (by rw [←Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let a := Subtype.val ∘ e.symm
  refine ⟨a,Subtype.val_injective.comp e.symm.injective,?_⟩
  rw [range_comp,e.symm.surjective.range_eq,image_univ,Subtype.range_coe]

theorem actualG_contract_of_delete_disconnect (M : Matroid E) (hM : CircuitConnected M)
    (hsize : 2 < M.E.ncard) (e : E) (he : e∈M.E) (hD : ¬ CircuitConnected (M ＼ {e})) :
    CircuitConnected (M ／ {e}) ∧ actualG M = actualG (M ／ {e}) := by
  have hc := (rankConnected_iff_circuitConnected M).mpr hM
  have hd : ¬RankIsConnected (M ＼ {e}) := hD ∘ (rankConnected_iff_circuitConnected _).mp
  have hK := (rankConnected_iff_circuitConnected _).mp (contract_rankConnected_of_not_delete M he hc hd)
  refine ⟨hK,?_⟩
  unfold RankIsConnected RankConnected at hd
  push Not at hd
  obtain ⟨A,B,hAB⟩ := hd
  rw [delete_ground] at hAB
  let G := M.E \ {e}
  have ah : A ⊆ G := by rw [show G=A∪B from hAB.2.2.2.1.symm]; exact subset_union_left
  have bh : B ⊆ G := by rw [show G=A∪B from hAB.2.2.2.1.symm]; exact subset_union_right
  have H : RankSplit (zRank M) G A B := ⟨hAB.1,hAB.2.1,hAB.2.2.1,hAB.2.2.2.1,
    by simpa only [zRank_delete_eq _ ah,zRank_delete_eq _ bh,zRank_delete_eq _ Subset.rfl] using hAB.2.2.2.2⟩
  have heA : e ∉ A := fun h => (ah h).2 rfl
  have heB : e ∉ B := fun h => (bh h).2 rfl
  have htop : zRank M M.E = zRank M G := by
    obtain ⟨X,hX,hXe⟩ := exists_base_avoiding (connected_nonloop_and_noncoloop M hM (by omega) he).2
    have Hx : X ⊆ G := fun _ hz => ⟨hX.subset_ground hz,fun eq => hXe (eq ▸ hz)⟩
    have eqR : zRank M X = zRank M M.E := by unfold zRank; rw [hX.eRk_eq_eRank, eRk_ground]
    exact le_antisymm (eqR ▸ zRank_mono M Hx) (zRank_mono M sdiff_subset)
  obtain ⟨hI,hL,hR,eqS⟩ := series_split_actual he hc H htop
  let L := M ／ B
  let R := M ／ A
  have cM : cleanGround M := fun i hi => connected_nonloop_and_noncoloop M hM (by omega) hi
  have hKs : 1 < (M ／ {e}).E.ncard := by rw [contract_ground]; have := ncard_sdiff_singleton_add_one he; omega
  have cK : cleanGround (M ／ {e}) := fun i hi => connected_nonloop_and_noncoloop _ hK hKs hi
  have ⟨cL,cR⟩ := series_clean_factors L R e hI
    (split_side_pivot_neither he hc H htop).1 (split_side_pivot_neither he hc (rankSplit_swap H) htop).1
    hL hR (eqS ▸ cM)
  obtain ⟨a,ha,haA⟩ := finite_set_chart A
  obtain ⟨b,hb,hbB⟩ := finite_set_chart B
  let f := jointChart e a b
  have hf := jointChart_inj e a b ha hb (by rw [haA,hbB]; exact H.2.2.1)
    (haA.symm ▸ heA) (hbB.symm ▸ heB)
  have fL : L.E = range (f ∘ pivotIndexLeft 0 0) := by
    rw [jointChart_left,chart_range_cases,haA]
    exact contract_split_side_ground he H
  have fR : R.E = range (f ∘ pivotIndexRight 0 0) := by
    rw [jointChart_right,chart_range_cases,hbB]
    exact contract_split_side_ground he (rankSplit_swap H)
  have hHa : 1 ≤ A.ncard := (Set.ncard_pos (s:=A)).mpr H.1
  have hHb : 1 ≤ B.ncard := (Set.ncard_pos (s:=B)).mpr H.2.1
  have hEq : actualH M = actualH (M ／ {e}) := by
    have Q := actual_seriesH_chart L R f hf 0 0 0 fL fR hI hL hR hHa hHb cL cR
      (eqS ▸ cK)
    exact eqS.symm ▸ Q
  rw [actualG_connected M hM ⟨e,he⟩ (by omega),
    actualG_connected _ hK ((Set.ncard_pos (s:=(M ／ {e}).E)).mp (by omega)) hKs,hEq]

theorem actualG_series_parallel : SeriesParallelReduction (actualG (E:=E)) := by
  intro M hM hsize e he
  constructor
  · exact actualG_contract_of_delete_disconnect M hM hsize e he
  · intro hn
    have dm : CircuitConnected M✶ := (rankConnected_iff_circuitConnected _).mp
      ((rankConnected_dual_iff M).mpr ((rankConnected_iff_circuitConnected _).mpr hM))
    have hdn : ¬CircuitConnected (M✶ ＼ {e}) := by
      rw [←dual_contract]
      exact fun q => hn ((rankConnected_iff_circuitConnected _).mp
        ((rankConnected_dual_iff _).mp ((rankConnected_iff_circuitConnected _).mpr q)))
    obtain ⟨hd,hG⟩ := actualG_contract_of_delete_disconnect M✶ dm hsize e he hdn
    rw [←dual_delete] at hd hG
    have hc : CircuitConnected (M ＼ {e}) := (rankConnected_iff_circuitConnected _).mp
      ((rankConnected_dual_iff _).mp ((rankConnected_iff_circuitConnected _).mpr hd))
    have hs : 2 ≤ (M ＼ {e}).E.ncard := by rw [delete_ground]; have := ncard_sdiff_singleton_add_one he; omega
    rw [actualG_dual_connected M hM (by omega), actualG_dual_connected _ hc hs] at hG
    exact ⟨hc,hG⟩

#print axioms actualG_series_parallel
end KiwiLean.Speyer.Structure
