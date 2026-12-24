module

public import KiwiLean.SpeyerP2bcSupport.P2cTwoSumAssembly

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set Polynomial
open scoped BigOperators Classical ENat
variable {E : Type*} [Finite E]

theorem proper_two_sep_dual_iff (M : Matroid E) (A B : Set E) :
    ProperTwoSeparation M✶ A B ↔ ProperTwoSeparation M A B := by
  rw [ProperTwoSeparation,ProperTwoSeparation,dual_ground]
  refine and_congr_right (fun hd => and_congr_right (fun hu =>
    and_congr_right (fun _ => and_congr_right (fun _ => ?_))))
  have hA : A⊆M.E := hu ▸ subset_union_left
  have hB : B⊆M.E := hu ▸ subset_union_right
  have u : M.E\A=B := hu ▸ union_sdiff_cancel_left (disjoint_iff_inter_eq_empty.mp hd).subset
  have v : M.E\B=A := hu ▸ union_sdiff_cancel_right (disjoint_iff_inter_eq_empty.mp hd).subset
  have a := zRank_dual_add M hA
  have b := zRank_dual_add M hB
  have e := zRank_dual_add M (Subset.rfl : M.E⊆M.E)
  rw [u] at a
  rw [v] at b
  rw [sdiff_self] at e
  have z : zRank M (∅ : Set E)=0 := by simp [zRank]
  have c := zCard_union hd
  rw [hu] at c
  omega

theorem proper_two_sep_of_delete_disconnect (M : Matroid E) (hm : CircuitConnected M)
    (sz : 4 ≤ M.E.ncard) {e : E} (he : e∈M.E) (hD : ¬CircuitConnected (M ＼ {e})) :
    ∃ A B, ProperTwoSeparation M A B := by
  let G := M.E\{e}
  have notG : e∉G := by simp [G]
  have hE : insert e G=M.E := by
    ext x; by_cases h : x=e <;> simp [G,h,he]
  have hc := (rankConnected_iff_circuitConnected M).mpr hm
  have hc' : RankConnected (zRank M) (insert e G) := hE.symm ▸ hc
  have hd : ¬RankIsConnected (M ＼ {e}) := hD ∘ (rankConnected_iff_circuitConnected _).mp
  unfold RankIsConnected RankConnected at hd
  push Not at hd
  obtain ⟨A,B,hAB⟩ := hd
  rw [delete_ground] at hAB
  have ah : A⊆G := by change A⊆M.E\{e}; rw [←hAB.2.2.2.1]; exact subset_union_left
  have bh : B⊆G := by change B⊆M.E\{e}; rw [←hAB.2.2.2.1]; exact subset_union_right
  have H : RankSplit (zRank M) G A B := ⟨hAB.1,hAB.2.1,hAB.2.2.1,hAB.2.2.2.1,
    by simpa only [zRank_delete_eq _ ah,zRank_delete_eq _ bh,zRank_delete_eq _ Subset.rfl] using hAB.2.2.2.2⟩
  have htop : zRank M M.E = zRank M G := by
    obtain ⟨X,hX,hXe⟩ := exists_base_avoiding (connected_nonloop_and_noncoloop M hm (by omega) he).2
    have Hx : X ⊆ G := fun _ hz => ⟨hX.subset_ground hz,fun eq => hXe (eq ▸ hz)⟩
    have eqR : zRank M X = zRank M M.E := by unfold zRank; rw [hX.eRk_eq_eRank, eRk_ground]
    exact le_antisymm (eqR ▸ zRank_mono M Hx) (zRank_mono M sdiff_subset)
  have W {C D : Set E} (hh : RankSplit (zRank M) G C D) (hDs : 2≤ D.ncard) :
      ProperTwoSeparation M (insert e C) D := by
    have inc := (rank_disconnect_delete hc' notG (hE.symm ▸ htop) hh).1
    obtain ⟨hnC,_,hcd,hU,hr⟩ := hh
    have hCG : C⊆G := hU ▸ subset_union_left
    have hDG : D⊆G := hU ▸ subset_union_right
    have nC : e∉C := fun q => notG (hCG q)
    have nD : e∉D := fun q => notG (hDG q)
    have low := zRank_mono M (subset_insert e C)
    have high := zRank_insert_le M e C
    have cardC := (ncard_pos (s:=C)).mpr hnC
    refine ⟨?_,?_,?_,hDs,by omega⟩
    · exact disjoint_insert_left.mpr ⟨nD,hcd⟩
    · rw [insert_union,hU,hE]
    · rw [ncard_insert_of_notMem nC]; omega
  by_cases bsz : 2≤ B.ncard
  · exact ⟨insert e A,B,W H bsz⟩
  · have K := ncard_sdiff_singleton_add_one he
    change G.ncard+1=M.E.ncard at K
    rw [←H.2.2.2.1,ncard_union_eq H.2.2.1] at K
    have T : RankSplit (zRank M) G B A :=
      ⟨H.2.1,H.1,H.2.2.1.symm,(union_comm _ _).trans H.2.2.2.1,by simpa only [add_comm] using H.2.2.2.2⟩
    exact ⟨insert e B,A,W T (by omega)⟩

theorem clean_three_connected_minors (M : Matroid E) (hm : CircuitConnected M)
    (sz : 4 ≤ M.E.ncard) (hn : ∀ A B, ¬ProperTwoSeparation M A B) {e : E} (he : e∈M.E) :
    CircuitConnected (M ＼ {e}) ∧ CircuitConnected (M ／ {e}) := by
  constructor
  · by_contra hd
    obtain ⟨A,B,H⟩ := proper_two_sep_of_delete_disconnect M hm sz he hd
    exact hn A B H
  · by_contra hk
    have hm' := (rankConnected_iff_circuitConnected M✶).mp
      ((rankConnected_dual_iff M).mpr ((rankConnected_iff_circuitConnected M).mpr hm))
    have hd : ¬CircuitConnected (M✶ ＼ {e}) := by
      rw [←dual_contract]
      exact fun q => hk ((rankConnected_iff_circuitConnected _).mp
        ((rankConnected_dual_iff _).mp ((rankConnected_iff_circuitConnected _).mpr q)))
    obtain ⟨A,B,H⟩ := proper_two_sep_of_delete_disconnect M✶ hm' (by rwa [dual_ground]) (by rwa [dual_ground]) hd
    exact hn A B ((proper_two_sep_dual_iff M A B).mp H)

#print axioms clean_three_connected_minors
end KiwiLean.Speyer.Structure.Cells
