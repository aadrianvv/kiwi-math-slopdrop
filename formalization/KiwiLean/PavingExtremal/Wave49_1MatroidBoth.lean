import KiwiLean.PavingExtremal.Wave49_1FromMatroid

namespace KiwiLean.Wave49_1
variable {E : Type*} [DecidableEq E] [Fintype E] {r : ℕ}

theorem small_extends_avoiding (P : Hyperplanes E r) (hr : 2≤r) (hN : 2≤Fintype.card E)
    (U : Finset E) (hU : U.card=r-1) (a : E) (ha : a∉U) :
    ∃ B∈bases P, U⊆B ∧ a∉B := by
  obtain ⟨F,hF,hUF⟩ := P.cover_small U hU
  have hU' : (insert a F).card < (Finset.univ : Finset E).card := by
    rw [Finset.card_univ]
    have := P.coloopless F hF
    have := Finset.card_insert_le a F
    omega
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hU'
  have hbF : b∉F := fun h => hb (Finset.mem_insert_of_mem h)
  have hbU : b∉U := fun h => hbF (hUF h)
  refine ⟨insert b U,(mem_bases P _).mpr ⟨?_,?_⟩,Finset.subset_insert _ _,?_⟩
  · rw [Finset.card_insert_of_notMem hbU,hU]; omega
  · intro G hG hsub
    have hEq := small_unique P hr U (le_of_eq hU.symm) F G hF hG hUF
      (fun _ h => hsub (Finset.mem_insert_of_mem h))
    exact hbF (hEq ▸ hsub (Finset.mem_insert_self _ _))
  · intro h
    rcases Finset.mem_insert.mp h with e|e
    · exact hb (e ▸ Finset.mem_insert_self _ _)
    · exact ha e

theorem toMatroid_paving (P : Hyperplanes E r) (hr : 2≤r) (hN : r≤Fintype.card E) :
    PavingInput (toMatroid P hr hN) r where
  ground := rfl
  base_size := fun Q hQ => ((mem_bases P _).mp ((isBase_toMatroid P hr hN Q).mp hQ)).1
  small_indep := by
    intro U hU
    obtain ⟨B,hB,hUB⟩ := small_extends P hr (by omega) U hU
    exact ((isBase_toMatroid P hr hN B).mpr hB).indep.subset (Finset.coe_subset.mpr hUB)
  no_coloop := by
    intro a ha
    have ht : r-1≤((Finset.univ : Finset E).erase a).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ]
      omega
    obtain ⟨U,hU,hUc⟩ := Finset.exists_subset_card_eq ht
    have hn : a∉U := fun ha' => Finset.notMem_erase a _ (hU ha')
    obtain ⟨B,hB,_,hna⟩ := small_extends_avoiding P hr (by omega) U hUc a hn
    exact hna (ha.mem_of_isBase ((isBase_toMatroid P hr hN B).mpr hB))

#print axioms toMatroid_paving
end KiwiLean.Wave49_1
