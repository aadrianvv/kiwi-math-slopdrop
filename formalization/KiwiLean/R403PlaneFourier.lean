import KiwiLean.R403TranslationPlane

/-! Fourier transforms of bounded fibre operators and of twisted translations.
The `2π` is accounted for by the shift in the dual variable. -/

open Filter MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Trace

variable {L E F H : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma fourier_clm_wave (A : F →L[ℂ] H) (q x : L) {g : L → F} (hg : Integrable g) :
    𝓕 (fun z : L => Complex.exp ((↑(2 * π * inner ℝ z q)) * Complex.I) • A (g z)) x =
      A (𝓕 g (x - q)) := by
  rw [Real.fourier_eq',Real.fourier_eq']
  have hm : Continuous (fun v : L =>
      Complex.exp (↑(-2 * π * inner ℝ v (x - q)) * Complex.I)) := by fun_prop
  have hh : Integrable (fun z : L =>
      Complex.exp (↑(-2 * π * inner ℝ z (x - q)) * Complex.I) • g z) := by
    refine hg.norm.mono' (hm.aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => by simp [norm_smul,Complex.norm_exp]
  rw [← A.integral_comp_comm hh]

  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [map_smul,smul_smul,← Complex.exp_add]
  congr 2
  rw [inner_sub_right]
  push_cast
  ring

lemma fourier_const_lift {A : F →L[ℂ] H}
    {J : Sections L F →L[ℂ] Sections L H} (act : Acts J (fun _ => A)) (f : Sections L F) :
    𝓕 (J f) = J (𝓕 f) := by
  let e (f : Sections L F) : Prop := 𝓕 (J f) = J (𝓕 f)
  have he : IsClosed {f | e f} :=
    isClosed_eq ((Lp.fourierTransformₗᵢ L H).continuous.comp J.continuous)
      (J.continuous.comp (Lp.fourierTransformₗᵢ L F).continuous)
  refine (SchwartzMap.denseRange_toLpCLM (E := L) (F := F) (μ := volume) (p := 2) (by norm_num)).induction_on (p := e) f he ?_
  intro g
  change 𝓕 (J (g.toLp 2)) = J (𝓕 (g.toLp 2))
  apply Lp.ext
  have gAE := SchwartzMap.coeFn_toLp g 2 volume
  have JA : ⇑(J (g.toLp 2)) =ᵐ[volume] fun z => A (g z) := by
    filter_upwards [act (g.toLp 2),gAE] with z hj hg
    rw [hj,hg]
  have aIntegrable : Integrable (fun z => A (g z)) := A.integrable_comp g.integrable
  filter_upwards [plancherel_repr _ aIntegrable JA,
    act (𝓕 (g.toLp 2)),plancherel_repr _ g.integrable gAE] with x hx hj hk
  rw [hx,hj,hk]
  simpa using fourier_clm_wave A (0 : L) x (g := g) g.integrable

lemma fourier_twisted_lift [CompleteSpace E] (t : L →L[ℝ] E) (T : E → H →L[ℂ] H) (y : E)
    {Y : EndSec L H} (act : Acts Y (twistedTranslation t T y)) (f : Sections L H) :
    ∀ᵐ x, (𝓕 (Y f) : Sections L H) x =
      T y ((𝓕 f : Sections L H) (x - (2 * π)⁻¹ • (t.adjoint y))) := by
  let q : L := (2 * π)⁻¹ • t.adjoint y
  have m : MeasurePreserving (fun x : L => x - q) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure L) (-q)
  let shift : Sections L H →L[ℂ] Sections L H :=
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x : L => x - q) m).toContinuousLinearMap
  have shift_ae (g : Sections L H) : ∀ᵐ x, shift g x = g (x - q) :=
    Lp.coeFn_compMeasurePreserving g m
  obtain ⟨A,hA⟩ := Acts.const L (T y)
  suffices hh : 𝓕 (Y f) = A (shift (𝓕 f)) by
    filter_upwards [hA (shift (𝓕 f)),shift_ae (𝓕 f)] with x hx hs
    rw [hh,hx,hs]
  let e (g : Sections L H) : Prop := 𝓕 (Y g) = A (shift (𝓕 g))
  have he : IsClosed {g | e g} :=
    isClosed_eq ((Lp.fourierTransformₗᵢ L H).continuous.comp Y.continuous)
      (A.continuous.comp (shift.continuous.comp (Lp.fourierTransformₗᵢ L H).continuous))
  refine (SchwartzMap.denseRange_toLpCLM (E := L) (F := H) (μ := volume) (p := 2)
    (by norm_num)).induction_on (p := e) f he ?_
  intro g
  change 𝓕 (Y (g.toLp 2)) = A (shift (𝓕 (g.toLp 2)))
  have gAE := SchwartzMap.coeFn_toLp g 2 volume
  let w (z : L) := Complex.exp ((↑(2 * π * inner ℝ z q)) * Complex.I)
  have hc : Continuous w := by unfold w; fun_prop
  have hw (z : L) : 2 * π * inner ℝ z q = inner ℝ (t z) y := by
    dsimp only [q]
    rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right]
    have hn : 2 * π ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    field_simp
  have gInt : Integrable (fun z => w z • T y (g z)) := by
    have I : Integrable (fun z => T y (g z)) := (T y).integrable_comp g.integrable
    refine I.norm.mono' (hc.aestronglyMeasurable.smul I.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => by simp [w,norm_smul,Complex.norm_exp]
  have glift : ⇑(Y (g.toLp 2)) =ᵐ[volume] fun z => w z • T y (g z) := by
    filter_upwards [act (g.toLp 2),gAE] with z h₁ h₂
    simpa [twistedTranslation,w,hw,h₂] using h₁
  apply Lp.ext
  filter_upwards [plancherel_repr _ gInt glift,hA (shift (𝓕 (g.toLp 2))),
    shift_ae (𝓕 (g.toLp 2)),
    m.quasiMeasurePreserving.ae_eq_comp (plancherel_repr _ g.integrable gAE)] with x hx hax hs hgx
  change (𝓕 (g.toLp 2) : Sections L H) (x - q) = 𝓕 (⇑g) (x - q) at hgx
  rw [hx,hax,hs,hgx]
  exact fourier_clm_wave (T y) q x g.integrable

lemma fourierInv_const_lift {A : F →L[ℂ] H}
    {J : Sections L F →L[ℂ] Sections L H} (act : Acts J (fun _ => A)) (f : Sections L F) :
    J (𝓕⁻ f) = 𝓕⁻ (J f) := by
  have h := fourier_const_lift act (𝓕⁻ f)
  rw [fourier_fourierInv_eq] at h
  rw [← h, fourierInv_fourier_eq]

#print axioms fourier_clm_wave
#print axioms fourier_const_lift
#print axioms fourier_twisted_lift

end KiwiLean.R403.Trace
