import KiwiLean.PavingExtremal.Wave49_1Rank3Main
import KiwiLean.PavingExtremal.Wave49_1Rank4

namespace KiwiLean.Wave49_1
variable {E : Type*} [DecidableEq E] [Fintype E] {r : ℕ}

theorem close_toMatroid_eq_block (P : Hyperplanes E r) (hr : 2≤r) (hN : r≤Fintype.card E)
    (U F : Finset E) (hu : U.card=r-1) (hf : F∈P.blocks) (hUF : U⊆F) :
    closeFin (toMatroid P hr hN) U=F := by
  let M := toMatroid P hr hN
  have p : PavingInput M r := toMatroid_paving P hr hN
  ext x
  change x∈(closeFin M U : Set E) ↔ x∈F
  rw [coe_closeFin]
  by_cases hx : x∈U
  · exact iff_of_true (M.subset_closure _ (by rw [p.ground]; exact Set.subset_univ _) hx) (hUF hx)
  have hE : x∈M.E := by rw [p.ground]; trivial
  have he : (insert x U).card=r := by rw [Finset.card_insert_of_notMem hx,hu]; omega
  have hInd : M.Indep (U : Set E) := p.small_indep U hu
  have hi : x∉M.closure U ↔ M.Indep (insert x U : Finset E) := by
    simpa using hInd.notMem_closure_iff_of_notMem hx hE
  have hb : M.Indep (insert x U : Finset E) ↔ insert x U∈bases P :=
    ⟨fun h => (isBase_toMatroid P hr hN _).mp (p.indep_large_isBase _ h (by omega)),
      fun h => ((isBase_toMatroid P hr hN _).mpr h).indep⟩
  rw [hb,mem_bases,and_iff_right he] at hi
  have hq : (∀ J∈P.blocks, ¬insert x U⊆J) ↔ x∉F := by
    constructor
    · intro h hx'
      exact h F hf (Finset.insert_subset_iff.mpr ⟨hx',hUF⟩)
    · intro h J hJ hsub
      have eq := small_unique P hr U (le_of_eq hu.symm) F J hf hJ hUF (fun _ hy =>
        hsub (Finset.mem_insert_of_mem hy))
      exact h (eq ▸ hsub (Finset.mem_insert_self _ _))
  simpa only [not_not] using not_congr (hi.trans hq)

theorem matroid_roundtrip_blocks (P : Hyperplanes E r) (hr : 2≤r) (hN : r≤Fintype.card E) :
    (fromMatroid (toMatroid_paving P hr hN) hr hN).blocks=P.blocks := by
  change closureBlocks (toMatroid P hr hN) r=P.blocks
  ext F
  constructor
  · intro h
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp h
    have hc := (Finset.mem_powersetCard.mp hu).2
    obtain ⟨G,hg,hug⟩ := P.cover_small U hc
    rw [close_toMatroid_eq_block P hr hN U G hc hg hug]
    exact hg
  · intro h
    obtain ⟨U,hU,hc⟩ := Finset.exists_subset_card_eq (P.size_low F h)
    exact Finset.mem_image.mpr ⟨U,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,
      close_toMatroid_eq_block P hr hN U F hc h hU⟩

theorem actual_fixed_line (H : Finset E) (hh : 3≤H.card)
    (hs : 2≤(outside H).card) (hq : (outside H).card+1≤H.card) :
    ∃ (M : Matroid E) (p : PavingInput M 3),
      let P := fromMatroid p (by decide) (by have := Finset.card_le_univ H; omega)
      H∈P.blocks ∧ (∀ F∈P.blocks,F.card≤H.card) ∧ (matroidBases M).card=lineBound H := by
  obtain ⟨P,hH,hMax,hCount⟩ := realize_fixed_line H hh hs hq
  have hN : 3≤Fintype.card E := hh.trans (Finset.card_le_univ H)
  let M := toMatroid P (by decide) hN
  let p := toMatroid_paving P (by decide) hN
  refine ⟨M,p,?_⟩
  dsimp only
  have hB : matroidBases M=bases P := by
    ext B
    exact (mem_matroidBases M B).trans (isBase_toMatroid P (by decide) hN B)
  rw [matroid_roundtrip_blocks,hB]
  exact ⟨hH,hMax,hCount⟩

omit [Fintype E] in
theorem rank3_packing_convention (H : Finset E) (hH : H.Nonempty) :
    (∀ A, IsPacking H 3 A → A.card≤1) ∧ ∃ A, IsPacking H 3 A ∧ A.card=1 := by
  constructor
  · intro A hA
    apply Finset.card_le_one.mpr
    intro U hU V hV
    by_contra hne
    have h := hA.2 _ hU _ hV hne
    omega
  · obtain ⟨x,hx⟩ := hH
    refine ⟨{{x}},⟨?_,?_⟩,by simp⟩
    · intro U hU
      obtain rfl := Finset.mem_singleton.mp hU
      simp [hx]
    · intro U hU V hV hn
      obtain rfl := Finset.mem_singleton.mp hU
      obtain rfl := Finset.mem_singleton.mp hV
      exact (hn rfl).elim

#print axioms matroid_roundtrip_blocks
#print axioms actual_fixed_line
#print axioms rank3_packing_convention
end KiwiLean.Wave49_1
