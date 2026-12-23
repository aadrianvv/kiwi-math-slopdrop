import KiwiLean.S0006.CrossoverDistanceScale

/-! Euclidean transport of the crossover distance estimates. The
conditional mass-bound statement is exact in the actual L² geometry. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal symmDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

noncomputable def crossAmbientBody (α : ℝ) : Set (WithLp 2 (ℝ × F)) :=
    {x | paramGauge α (axial (axis F)) x≤1}

lemma crossAmbient_preimage (α : ℝ) (ha : 0≤α) :
    (toLp 2 : ℝ × F → WithLp 2 (ℝ × F)) ⁻¹' crossAmbientBody (F:=F) α = crossOriginalProduct F α := by
  ext ⟨z,y⟩
  exact crossover_slice_iff α z ha y

theorem crossover_relative_distance_euclidean_from_mass_bounds
    (n : ℕ) (hn : 100≤n) (hd : Module.finrank ℝ F=n-1)
    (κ A B : ℝ) (hκ : 0<κ) (hκ1 : κ≤1) (hA : 0<A) (hB : 0<B)
    (hlo : A*((volume : Measure F).real (closedBall 0 1)/Real.sqrt (Real.sqrt (n:ℝ))) ≤
      (volume : Measure (WithLp 2 (ℝ × F))).real (crossAmbientBody (F:=F) (1/2+κ/Real.sqrt (n:ℝ))))
    (hhi : (volume : Measure (WithLp 2 (ℝ × F))).real (crossAmbientBody (F:=F) (1/2+κ/Real.sqrt (n:ℝ))) ≤
      B*((volume : Measure F).real (closedBall 0 1)/Real.sqrt (Real.sqrt (n:ℝ)))) :
    (∀ D : Set (WithLp 2 (ℝ × F)), Convex ℝ D →
      ENNReal.ofReal ((κ^2*Real.sqrt κ/(240*B))*
        (volume : Measure (WithLp 2 (ℝ × F))).real (crossAmbientBody (F:=F) (1/2+κ/Real.sqrt (n:ℝ)))) ≤
        volume (crossAmbientBody (F:=F) (1/2+κ/Real.sqrt (n:ℝ)) ∆ D)) ∧
    ∃ D : Set (WithLp 2 (ℝ × F)), Convex ℝ D ∧
      D=convexHull ℝ (crossAmbientBody (F:=F) (1/2+κ/Real.sqrt (n:ℝ))) ∧
      volume (crossAmbientBody (F:=F) (1/2+κ/Real.sqrt (n:ℝ)) ∆ D) ≠ ⊤ ∧
      (volume : Measure (WithLp 2 (ℝ × F))).real (crossAmbientBody (F:=F) (1/2+κ/Real.sqrt (n:ℝ)) ∆ D) ≤
        ((64*Real.exp 8/A)*(κ^2*Real.sqrt κ))*
        (volume : Measure (WithLp 2 (ℝ × F))).real (crossAmbientBody (F:=F) (1/2+κ/Real.sqrt (n:ℝ))) := by
  let α : ℝ := 1/2+κ/Real.sqrt (n:ℝ)
  let T := crossAmbientBody (F:=F) α
  have ha : 0≤α := by dsimp [α]; positivity
  let L := MeasurableEquiv.toLp 2 (ℝ × F)
  have hp := WithLp.volume_preserving_toLp ℝ F
  have hpre : L ⁻¹' T = crossOriginalProduct F α := crossAmbient_preimage α ha
  have hmass := hp.measure_preimage_emb L.measurableEmbedding T
  change volume (L ⁻¹' T)=volume T at hmass
  rw [hpre] at hmass
  have hrMass : (volume : Measure (ℝ × F)).real (crossOriginalProduct F α) =
      (volume : Measure (WithLp 2 (ℝ × F))).real T := by simp only [measureReal_def,hmass]
  have hlo' := hlo
  change _≤volume.real T at hlo'
  rw [←hrMass] at hlo'
  have hhi' := hhi
  change volume.real T≤_ at hhi'
  rw [←hrMass] at hhi'
  obtain ⟨hl,hu⟩ := crossover_relative_distance_from_mass_bounds n hn hd κ A B hκ hκ1 hA hB hlo' hhi'
  constructor
  · intro D hD
    let D' := L ⁻¹' D
    have hD' : Convex ℝ D' := hD.linear_preimage (WithLp.linearEquiv 2 ℝ (ℝ × F)).symm.toLinearMap
    have hh := hl D' hD'
    change ENNReal.ofReal ((κ^2*Real.sqrt κ/(240*B))*volume.real (crossOriginalProduct F α)) ≤
      volume (crossOriginalProduct F α ∆ D') at hh
    have he := hp.measure_preimage_emb L.measurableEmbedding (T ∆ D)
    change volume (L ⁻¹' (T ∆ D))=volume (T ∆ D) at he
    rw [preimage_symmDiff,hpre] at he
    change volume (crossOriginalProduct F α ∆ D')=volume (T ∆ D) at he
    simpa only [hrMass,he] using hh
  · obtain ⟨D',hD',hHull,hfin,hh⟩ := hu
    let D := L '' D'
    have hD : Convex ℝ D := hD'.linear_image (WithLp.linearEquiv 2 ℝ (ℝ × F)).symm.toLinearMap
    have he := hp.measure_preimage_emb L.measurableEmbedding (T ∆ D)
    change volume (L ⁻¹' (T ∆ D))=volume (T ∆ D) at he
    rw [preimage_symmDiff,hpre,preimage_image_eq _ L.injective] at he
    have hImg : L '' crossOriginalProduct F α=T := by rw [←hpre,image_preimage_eq _ L.surjective]
    have hull : D=convexHull ℝ T := by
      change L '' D'= _
      rw [hHull]
      have hhull := (WithLp.linearEquiv 2 ℝ (ℝ × F)).symm.toLinearMap.image_convexHull (crossOriginalProduct F α)
      change L '' convexHull ℝ (crossOriginalProduct F α) = convexHull ℝ (L '' (crossOriginalProduct F α)) at hhull
      exact hhull.trans (congrArg (convexHull ℝ) hImg)
    refine ⟨D,hD,hull,he ▸ hfin,?_⟩
    change volume.real (crossOriginalProduct F α ∆ D')≤
      ((64*Real.exp 8/A)*(κ^2*Real.sqrt κ))*volume.real (crossOriginalProduct F α) at hh
    simpa only [hrMass,measureReal_def,hmass,he] using hh

end KiwiLean.S0006
