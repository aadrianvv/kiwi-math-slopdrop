module

public import KiwiLean.S0410.CensusSpec
public import KiwiLean.S0410.Order

@[expose] public section

namespace KiwiLean.S0410

theorem mid_not_pure_of_chunkCensus (hchunk : chunkCensus = true) :
    ¬ PureO (n := 3) midH := by
  classical
    rintro ⟨d, F, hF, hdeg, hprof⟩
    have hd9 : d = 9 := degree_eq_nine_of_mid hF hdeg hprof
    subst d
    have hcard : F.card = 4 := card_eq_four_of_mid hdeg hprof
    obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hFeq⟩ :=
      exists_ordered_quartet F hdeg hcard
    have hi : i < 55 := by omega
    have hj : j < 55 := by omega
    have hk : k < 55 := by omega
    have hprof' (q : ℕ) :
        quartetProfile (facet i) (facet j) (facet k) (facet l) q = midH q := by
      rw [quartetProfile,
        ← divisorProfile_map_toFun [facet i, facet j, facet k, facet l] q, hFeq]
      exact hprof q
    have hbad : midpointBad i j k l = true := by
      simp only [midpointBad, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · apply (quartetCovers_iff 5 i j k l).mpr
        rw [hprof']
        decide +kernel
      · rw [fastProfile4_eq i j k l 7 (by decide) (by decide) hi hj hk hl, hprof']
        decide +kernel
      · rw [fastProfile4_eq i j k l 8 (by decide) (by decide) hi hj hk hl, hprof']
        decide +kernel
      · rw [fastProfile4_eq i j k l 6 (by decide) (by decide) hi hj hk hl, hprof']
        decide +kernel
    have hfalse := midpointBad_eq_false_of_chunkCensus hchunk hij hjk hkl hl
    simp [hbad] at hfalse

#print axioms mid_not_pure_of_chunkCensus

end KiwiLean.S0410
