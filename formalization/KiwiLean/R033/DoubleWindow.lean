import KiwiLean.R033.DoubleRestoration

/-! Restore the stationary law on the actual independent reversed
slab samples. Both halves use exactly the same exponential envelope. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

abbrev DoubleWorld (F : FBM.{0} (1/2)) (G : PathLaw stationary) (K : ℕ) :=
  ((Fin K → F.Ω) × (Fin K → F.Ω)) × G.Ω

def doubleMeasure (F : FBM.{0} (1/2)) (G : PathLaw stationary) (K : ℕ) :
    Measure (DoubleWorld F G K) :=
  ((reverseWindowMeasure F K).prod (reverseWindowMeasure F K)).prod G.μ

instance doubleMeasure_prob (F : FBM.{0} (1/2)) (G : PathLaw stationary) (K : ℕ) :
    IsProbabilityMeasure (doubleMeasure F G K) := by
  unfold doubleMeasure
  infer_instance

def doubleWindow (F : FBM.{0} (1/2)) (G : PathLaw stationary) (l : ℝ) (K : ℕ)
    (z : DoubleWorld F G K) : DoubleState :=
  ((reverseWindowHistory F l 0 K z.1.1 0, reverseWindowHistory F l 0 K z.1.2 0), G.path z.2)

def doublePass (F : FBM.{0} (1/2)) (G : PathLaw stationary) (l : ℝ) (K : ℕ) :=
  doubleWindow F G l K ⁻¹' doubleTest (exp l) (-l)

def doubleCap (F : FBM.{0} (1/2)) (G : PathLaw stationary) (l : ℝ) (K : ℕ) (D : ℝ) :=
  let A := reverseWindowEvent F l 0 K (exteriorCap D)
  (A ×ˢ A) ×ˢ (univ : Set G.Ω)

theorem doubleWindow_meas (F : FBM.{0} (1/2)) (G : PathLaw stationary) (l : ℝ) (K : ℕ) :
    Measurable (doubleWindow F G l K) := by
  have m := (reverseAt_continuous 0).measurable.comp (reverseWindowHistory_meas F l 0 K)
  exact ((m.comp (measurable_fst.comp measurable_fst)).prodMk
    (m.comp (measurable_snd.comp measurable_fst))).prodMk (G.path_meas.comp measurable_snd)

theorem doublePass_meas (F : FBM.{0} (1/2)) (G : PathLaw stationary) (l : ℝ) (K : ℕ) :
    MeasurableSet (doublePass F G l K) := (doubleWindow_meas ..) (doubleTest_meas ..)

theorem doubleCap_meas (F : FBM.{0} (1/2)) (G : PathLaw stationary) (l : ℝ) (K : ℕ) (D : ℝ) :
    MeasurableSet (doubleCap F G l K D) :=
  ((reverseWindowEvent_meas ..).prod (reverseWindowEvent_meas ..)).prod MeasurableSet.univ

theorem double_pass_mass (F : FBM.{0} (1/2)) (G : PathLaw stationary) {l : ℝ} {K : ℕ}
    (wide : l ≤ reverseClock 0 1) (cover : reverseClock 0 K ≤ l) :
    (doubleMeasure F G K).real (doublePass F G l K) = survival G.samples G.μ (2*(-l)) := by
  obtain ⟨Q,T,p,read⟩ := reverseWindow_law F wide cover
  have eq : Q.path ∘ T = fun w => reverseWindowHistory F l 0 K w 0 := by
    funext w
    ext t
    exact read w t
  have hp := (joinPathLaw_preserving Q).comp p
  rw [eq] at hp
  have pres : MeasurePreserving (doubleWindow F G l K) (doubleMeasure F G K)
      (doubleLaw G (joinPathLaw Q) : Measure DoubleState) :=
    (hp.prod hp).prod (joinPathLaw_preserving G)
  have aux (u : ℝ) (un : u ≤ 0) : ∀ P : PathLaw (windowKernel (exp u) (exp 0)),
      (doubleLaw G (joinPathLaw P) : Measure DoubleState).real (doubleTest (exp u) (-u)) =
        survival G.samples G.μ (2*(-u)) := by
    obtain ⟨t,rfl⟩ := neg_surjective u
    intro P
    rw [neg_neg]
    exact double_restoration G P (neg_nonpos.mp un)
  rw [doublePass,measureReal_def,pres.measure_preimage (doubleTest_meas ..).nullMeasurableSet]
  exact aux l (reverseWindow_lt wide).le Q

#print axioms double_pass_mass
end KiwiLean.R033
