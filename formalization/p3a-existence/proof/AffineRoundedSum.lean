import AffineRoundedSection

namespace KiwiLean.P3a
open scoped BigOperators Classical
local instance optionOrder (ι : Type*) [LinearOrder ι] : LinearOrder (Option ι) :=
  inferInstanceAs (LinearOrder (WithBot ι))

theorem lowerGridIndex {ι : Type*} (I : Finset ι) (s : ι→ℤ) :
    (lowerCandidates I s).Nonempty := ⟨none,none_mem_lowerCandidates I s⟩

theorem upperGridIndex {ι : Type*} (I : Finset ι) (s : ι→ℤ) :
    (upperCandidates I s).Nonempty := ⟨none,none_mem_upperCandidates I s⟩

theorem affine_rounded_sum_as_cells {σ ι : Type*} [Fintype σ] [LinearOrder ι]
    (I : Finset ι) (s : ι→ℤ) (b : ι→IntAffine σ) (U : IntAffine σ)
    (r x : σ→ℤ) (M : ℤ) (hd : ∀ i∈I,s i≠0 → s i∣M)
    (P : Polynomial (MvPolynomial σ ℚ)) :
    let y := fun j => r j+M*x j
    let L := lowerCandidates I s
    let H := upperCandidates I s
    let lo := lowerGridCandidates s b r M
    let hi := upperGridCandidates s b U r M
    let G := zeroGridGuards I s b r M
    (∑ p∈L ×ˢ H,(affineEndpointPiece L H G lo hi P p.1 p.2).eval x) =
      ∑ k∈Finset.Icc 0 (U.eval y),
        if ∀ i∈I,0≤s i*k+(b i).eval y then
          (P.map (MvPolynomial.eval (fun j => (x j:ℚ)))).eval (k:ℚ)
        else 0 := by
  classical
  dsimp only
  rw [affine_endpoint_sum_as_cells _ _ _ (lowerGridIndex I s) (upperGridIndex I s)]
  dsimp only
  let L := lowerCandidates I s
  let H := upperCandidates I s
  let lo := lowerGridCandidates s b r M
  let hi := upperGridCandidates s b U r M
  let l := (L.image (fun i => (lo i).eval x)).max' ((lowerGridIndex I s).image _)
  let u := -((H.image (fun i => -(hi i).eval x)).max' ((upperGridIndex I s).image _))
  let G := zeroGridGuards I s b r M
  let y := fun j => r j+M*x j
  let T := (Finset.Icc 0 (U.eval y)).filter (fun k : ℤ => ∀ i∈I,0≤s i*k+(b i).eval y)
  let f := fun k : ℤ => (P.map (MvPolynomial.eval (fun j => (x j:ℚ)))).eval (k:ℚ)
  rw [←Finset.sum_filter]
  change (if ∀ g∈G,0≤g.eval x then ∑ k∈Finset.Icc l u,f k else 0) = ∑ k∈T,f k
  · have hT (k : ℤ) : k∈T ↔ k∈Finset.Icc l u ∧ ∀ g∈G,0≤g.eval x := by
      simp only [T,Finset.mem_filter,Finset.mem_Icc]
      have hs := affine_rounded_section_candidates I s b U r x M k hd
      dsimp only at hs
      rw [and_assoc,hs,←and_assoc]
      apply and_congr_left
      intro _
      constructor
      · rintro ⟨hlo,hhi⟩
        refine ⟨Finset.max'_le _ _ _ (fun t ht => ?_),?_⟩
        · obtain ⟨i,hiI,rfl⟩ := Finset.mem_image.mp ht
          exact hlo i hiI
        · change k ≤ -((H.image (fun i => -(hi i).eval x)).max' _)
          have hh : (H.image (fun i => -(hi i).eval x)).max' ((upperGridIndex I s).image _) ≤ -k := by
            apply Finset.max'_le
            intro t ht
            obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
            linarith only [hhi j hj]
          omega
      · rintro ⟨hl,hu⟩
        refine ⟨fun i hiI => (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hiI)).trans hl,?_⟩
        intro j hj
        have hj' : -(hi j).eval x ≤ (H.image (fun i => -(hi i).eval x)).max'
            ((upperGridIndex I s).image _) := Finset.le_max' _ _ (Finset.mem_image_of_mem (fun i => -(hi i).eval x) hj)
        change k ≤ -((H.image (fun i => -(hi i).eval x)).max' _) at hu
        linarith only [hu,hj']
    by_cases h : ∀ g∈G,0≤g.eval x
    · have he : T=Finset.Icc l u := Finset.ext (fun k => by rw [hT, and_iff_left h])
      rw [ite_eq_left h, he]
    · have he : T=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => h ((hT k).mp hk).2)
      rw [ite_eq_right h, he, Finset.sum_empty]

#print axioms affine_rounded_sum_as_cells
end KiwiLean.P3a
