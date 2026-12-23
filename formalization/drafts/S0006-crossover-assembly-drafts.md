# Unverified crossover end-to-end assembly checkpoint

These Lean drafts are **not verified** and not imported by the library. They preserve work to resume after a reset. Promote to `.lean` only after compiling strictly with the pinned toolchain and checking endpoint axioms.

## CrossoverActualQ.lean

```lean
import KiwiLean.S0006.CrossoverSpan
import KiwiLean.S0006.InverseGram

/-! The exact original physical sampled-section event equals the inverse
Gram criterion, rather than a statement about externally supplied vectors. -/
namespace KiwiLean.S0006
open Set WithLp
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
set_option linter.unusedSectionVars false

theorem actual_crossover_section_iff_Q {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ × F) (hp : ∀ i, (p i).2≠0)
    (hw : LinearIndependent ℝ (fun i => radialDirection (p i).2))
    (hd : 2≤Fintype.card ι) {α : ℝ} (ha : 1/2<α) (ha1 : α<1) :
    Convex ℝ ({x : WithLp 2 (ℝ × F) | paramGauge α (axial (axis F)) x≤1} ∩
      (Submodule.span ℝ (range (fun i => toLp 2 (p i))) : Set (WithLp 2 (ℝ × F)))) ↔
      inverseGramQ (fun i => radialDirection (p i).2) (fun i => sampleSlope (p i)) ≤
        1/(2*α-1) := by
  rw [physical_samples_span_eq p hp]
  exact convex_sampled_span_iff_inverseGramQ (fun i => sampleSlope (p i))
      (fun i => radialDirection (p i).2) hw hd ha ha1

theorem actual_nearcritical_section_iff_Q {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ × F) (hp : ∀ i, (p i).2≠0)
    (hw : LinearIndependent ℝ (fun i => radialDirection (p i).2))
    (hd : 2≤Fintype.card ι) {κ : ℝ} (hκ : 0<κ)
    (n : ℕ) (hn : 0<n) (ha1 : 1/2+κ/Real.sqrt (n:ℝ)<1) :
    Convex ℝ ({x : WithLp 2 (ℝ × F) |
      paramGauge (1/2+κ/Real.sqrt (n:ℝ)) (axial (axis F)) x≤1} ∩
      (Submodule.span ℝ (range (fun i => toLp 2 (p i))) : Set (WithLp 2 (ℝ × F)))) ↔
      inverseGramQ (fun i => radialDirection (p i).2) (fun i => sampleSlope (p i)) ≤
        Real.sqrt (n:ℝ)/(2*κ) := by
  have hn' : 0<Real.sqrt (n:ℝ) := by positivity
  have ha : 1/2 < 1/2+κ/Real.sqrt (n:ℝ) := by
    linarith [div_pos hκ hn']
  rw [actual_crossover_section_iff_Q p hp hw hd ha ha1]
  have he : 1/(2*(1/2+κ/Real.sqrt (n:ℝ))-1)=Real.sqrt (n:ℝ)/(2*κ) := by
    field_simp [hn'.ne',hκ.ne']
    ring
  rw [he]

#print axioms actual_crossover_section_iff_Q
#print axioms actual_nearcritical_section_iff_Q
end KiwiLean.S0006

```

## CrossoverEvent.lean

```lean
import KiwiLean.S0006.CrossoverTransport
import KiwiLean.S0006.CrossoverActualQ

/-! The exact sampled-section event under uniform volume is the sublevel
event of the normalized, actual inverse-Gram statistic. Only the
full-rank-almost-sure fact is supplied here; the Gaussian law proves it. -/
namespace KiwiLean.S0006
open MeasureTheory MeasureTheory.Measure Metric Set WithLp Filter
open scoped ENNReal
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
set_option linter.unusedSectionVars false

def crossoverSectionEvent (α : ℝ) (ι : Type*) : Set (ι → WithLp 2 (ℝ × F)) :=
  {p | Convex ℝ (crossoverAmbientBody F α ∩
    (Submodule.span ℝ (range p) : Set (WithLp 2 (ℝ × F))))}

theorem crossover_event_measure_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (ha : 1/2<α) (ha1 : α<1) (hd : 2≤Fintype.card ι)
    (hLI : ∀ᵐ p ∂(Measure.pi (fun _ : ι =>
      uniformIn (axisRadius ⁻¹' crossoverBodyShape α : Set (ℝ × F)))),
      LinearIndependent ℝ (fun i => radialDirection (p i).2)) :
    (Measure.pi (fun _ : ι => uniformIn (crossoverAmbientBody F α)))
        (crossoverSectionEvent α ι) =
      (Measure.pi (fun _ : ι => uniformIn (axisRadius ⁻¹' crossoverBodyShape α : Set (ℝ × F))))
        {p | inverseGramQ (fun i => radialDirection (p i).2) (fun i => sampleSlope (p i)) ≤
          1/(2*α-1)} := by
  let μ := Measure.pi (fun _ : ι => uniformIn (axisRadius ⁻¹' crossoverBodyShape α : Set (ℝ × F)))
  let e := MeasurableEquiv.piCongrRight (fun _ : ι => MeasurableEquiv.toLp 2 (ℝ × F))
  have he : μ.map e = Measure.pi (fun _ : ι => uniformIn (crossoverAmbientBody F α)) :=
    crossover_iid_transport (F:=F) α (by linarith) ha1
  rw [←he,e.map_apply]
  apply measure_congr
  filter_upwards [hLI] with p hp
  have hn : ∀ i, (p i).2≠0 := by
    intro i hi
    have H := hp.ne_zero i
    exact H (by simp [radialDirection,hi])
  change Convex ℝ ({x : WithLp 2 (ℝ × F) | paramGauge α (axial (axis F)) x≤1} ∩
      (Submodule.span ℝ (range (fun i => toLp 2 (p i))) : Set (WithLp 2 (ℝ × F)))) ↔ _
  exact actual_crossover_section_iff_Q p hn hp hd ha ha1

#print axioms crossover_event_measure_eq
end KiwiLean.S0006

```

## CrossoverProbability.lean

```lean
import KiwiLean.S0006.CrossoverEvent
import KiwiLean.S0006.PhysicalPolar
import KiwiLean.S0006.GramCoupling

/-! Exact equality of the original iid uniform-volume section-convexity
probability and the physical inverse-Gram sublevel probability under the
one actual Gaussian-polar coupling. -/
namespace KiwiLean.S0006
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set WithLp Filter
open scoped ENNReal
set_option linter.unusedSectionVars false

noncomputable def sectionConvProbability (n l : ℕ) (α : ℝ) : ℝ≥0∞ :=
  (Measure.pi (fun _ : Fin l => uniformIn (crossoverAmbientBody (EuclideanSpace ℝ (Fin (n-1))) α)))
    (crossoverSectionEvent α (Fin l))

theorem sectionConvProbability_eq_coupling (n l : ℕ) (hn : 2≤n) (hl : 2≤l)
    (hl' : l≤n-1) (α : ℝ) (ha : 1/2<α) (ha1 : α<1) :
    sectionConvProbability n l α =
      (gramCoupling (Fin (n-1)) (Fin l) (physicalSlopeLaw (Fin (n-1)) α))
        {p | inverseGramQ p.1 (slopeCoordinates p)≤1/(2*α-1)} := by
  let I := Fin (n-1)
  let J := Fin l
  let _ : Nonempty I := ⟨⟨0,by dsimp [I]; omega⟩⟩
  let μ := physicalSlopeLaw I α
  let M := Measure.pi (fun _ : J => crossoverPhysLaw I α)
  let W := gaussDirectionColumns I J
  let H := physicalSlopeColumns I J α
  let σ : (J→ℝ × EuclideanSpace ℝ I) → (J→EuclideanSpace ℝ I) × (J→ℝ) :=
    fun p => (fun i => radialDirection (p i).2,fun i => sampleSlope (p i))
  have hσ : Measurable σ := by
    dsimp [σ]
    unfold sampleSlope radialDirection
    fun_prop
  let _ : IsProbabilityMeasure (crossoverPhysLaw I α) := crossoverVolume_prob α (by linarith) ha1
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (by unfold sampleSlope; fun_prop : AEMeasurable sampleSlope (crossoverPhysLaw I α))).mpr inferInstance
  have he : M.map σ = W.prod H := crossover_sample_split α (by linarith) ha1
  have hW : ∀ᵐ w ∂W, LinearIndependent ℝ w := directionColumns_linearIndependent (I:=I) l (by simpa [I] using hl')
  have hp : ∀ᵐ q ∂W.prod H, LinearIndependent ℝ q.1 := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    rw [(measurePreserving_fst (μ:=W) (ν:=H)).map_eq]
    exact hW
  have hLI : ∀ᵐ p ∂M, LinearIndependent ℝ (fun i => radialDirection (p i).2) := by
    apply ae_of_ae_map hσ.aemeasurable
    rw [he]
    exact hp
  unfold sectionConvProbability
  rw [crossover_event_measure_eq (F:=EuclideanSpace ℝ I) α ha ha1 (by simpa [J] using hl) hLI]
  let R : Set ((J→EuclideanSpace ℝ I) × (J→ℝ)) :=
    {q | inverseGramQ q.1 q.2≤1/(2*α-1)}
  have hr : MeasurableSet R := measurableSet_le measurable_inverseGramQ_joint measurable_const
  change M (σ ⁻¹' R) = _
  rw [← Measure.map_apply hσ hr,he,←(gramCoupling_direction_slope (I:=I) (J:=J) μ).map_eq,
    Measure.map_apply (gramCoupling_direction_slope (I:=I) (J:=J) μ).measurable hr]
  rfl

#print axioms sectionConvProbability_eq_coupling
end KiwiLean.S0006

```

## CrossoverRealBounds.lean

```lean
import KiwiLean.S0006.CrossoverCDF
import KiwiLean.S0006.CrossoverRandomThreshold

/-! The finite event inequalities in real-valued probability form. No
infinite measure or infinite error integral is silently converted to zero. -/
namespace KiwiLean.S0006
open MeasureTheory Set
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem sublevel_perturbation_bound_real (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (t ε : ℝ) (hε : 0<ε)
    (hfin : (∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ) ≠∞) :
    μ.real {w | X w≤t} ≤ μ.real {w | Y w≤t+ε} +
      (∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ).toReal / ε := by
  let e := ∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ
  have he : e / ENNReal.ofReal ε ≠∞ :=
    ENNReal.div_ne_top hfin (ENNReal.ofReal_ne_zero_iff.mpr hε)
  have h := sublevel_perturbation_bound μ X Y hX hY t ε hε
  have H := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,he⟩) h
  rw [ENNReal.toReal_add (measure_ne_top μ _) he,ENNReal.toReal_div,
    ENNReal.toReal_ofReal hε.le] at H
  exact H

theorem sublevel_perturbation_reverse_real (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (t ε : ℝ) (hε : 0<ε)
    (hfin : (∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ) ≠∞) :
    μ.real {w | Y w≤t-ε} ≤ μ.real {w | X w≤t} +
      (∫⁻ w, ENNReal.ofReal |X w-Y w| ∂μ).toReal / ε := by
  have hfin' : (∫⁻ w, ENNReal.ofReal |Y w-X w| ∂μ) ≠∞ := by simpa only [abs_sub_comm] using hfin
  simpa only [sub_add_cancel,abs_sub_comm] using
    sublevel_perturbation_bound_real μ Y X hY hX (t-ε) ε hε hfin'

theorem random_threshold_lower_real (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → ℝ)
    (t δ : ℝ) :
    μ.real {w | t+δ≤Y w} ≤ μ.real {w | X w≤Y w} + μ.real {w | δ≤|X w-t|} := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,measure_ne_top μ _⟩)
    (random_threshold_lower μ X Y t δ)
  rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h

theorem random_threshold_upper_real (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → ℝ)
    (t δ : ℝ) :
    μ.real {w | X w≤Y w} ≤ μ.real {w | t-δ≤Y w} + μ.real {w | δ≤|X w-t|} := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,measure_ne_top μ _⟩)
    (random_threshold_upper μ X Y t δ)
  rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h

#print axioms sublevel_perturbation_bound_real
#print axioms random_threshold_lower_real
end KiwiLean.S0006

```

## CrossoverMovingCDF.lean

```lean
import KiwiLean.S0006.CrossoverRandomThreshold

/-! A moving deterministic threshold and an L¹ coupling error can be passed
to a limiting CDF using only convergence near the target continuity point. -/
namespace KiwiLean.S0006
open Filter
open scoped Topology

theorem cdf_limit_moving_threshold
    (p e tN : ℕ→ℝ) (g : ℕ→ℝ→ℝ) (F : ℝ→ℝ) (t : ℝ)
    (ht : Tendsto tN atTop (𝓝 t)) (he : Tendsto e atTop (𝓝 0))
    (hF : ContinuousAt F t)
    (hg : ∃ ρ>0, ∀ s, dist s t<ρ → Tendsto (fun n => g n s) atTop (𝓝 (F s)))
    (hmono : ∀ n, Monotone (g n))
    (hlo : ∀ δ>0, ∀ᶠ n in atTop, g n (tN n-δ) ≤ p n + e n/δ)
    (hhi : ∀ δ>0, ∀ᶠ n in atTop, p n ≤ g n (tN n+δ) + e n/δ) :
    Tendsto p atTop (𝓝 (F t)) := by
  let e' : ℕ→ℝ := fun n => 2*e n
  have he' : Tendsto e' atTop (𝓝 0) := by simpa [e'] using he.const_mul (2:ℝ)
  apply cdf_limit_local_sandwich p e' g F t hF he' hg
  · intro δ hδ
    have H := Metric.tendsto_nhds.mp ht (δ/2) (by linarith)
    filter_upwards [H,hlo (δ/2) (by linarith)] with n htn hl
    have htn' := abs_lt.mp (by simpa [Real.dist_eq] using htn : |tN n-t|<δ/2)
    have hmono' := hmono n (show t-δ≤tN n-δ/2 by linarith)
    have heq : e n/(δ/2)=e' n/δ := by dsimp [e']; field_simp [hδ.ne']
    rw [←heq]
    exact hmono'.trans hl
  · intro δ hδ
    have H := Metric.tendsto_nhds.mp ht (δ/2) (by linarith)
    filter_upwards [H,hhi (δ/2) (by linarith)] with n htn hu
    have htn' := abs_lt.mp (by simpa [Real.dist_eq] using htn : |tN n-t|<δ/2)
    have hmono' := hmono n (show tN n+δ/2≤t+δ by linarith)
    have heq : e n/(δ/2)=e' n/δ := by dsimp [e']; field_simp [hδ.ne']
    rw [←heq]
    exact hu.trans (add_le_add_right hmono' _)

#print axioms cdf_limit_moving_threshold
end KiwiLean.S0006

```

## CrossoverNormalizedChi.lean

```lean
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic

/-! Exact normalization of the inverse-chi comparison and conversion into
a random threshold for the chi-square survival probability. -/
namespace KiwiLean.S0006
open MeasureTheory Set Filter
open scoped ENNReal

theorem normalized_inverseChi_value {n m k d H X : ℝ} (hn : 0<n) (hk : 0<k) (hd : 0<d) :
    (m*(H*X⁻¹))/(k*Real.sqrt n/d) =
      (m/n)*(Real.sqrt n*H/k)/(X/d) := by
  have hs : 0<Real.sqrt n := Real.sqrt_pos.2 hn
  by_cases hx : X=0
  · simp [hx]
  · field_simp [hn.ne',hk.ne',hd.ne',hs.ne',hx]
    rw [← Real.sq_sqrt hn.le]
    ring

theorem inverseChi_threshold_iff {a x s : ℝ} (hx : 0<x) (hs : 0<s) :
    a/x≤s ↔ a/s≤x := by
  rw [div_le_iff₀ hx,div_le_iff₀ hs,mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem inverseChi_threshold_measure (μ : Measure Ω) (A X : Ω→ℝ) {s : ℝ} (hs : 0<s)
    (hX : ∀ᵐ w ∂μ, 0<X w) :
    μ {w | A w/X w≤s} = μ {w | A w/s≤X w} := by
  apply measure_congr
  filter_upwards [hX] with w hw
  exact inverseChi_threshold_iff hw hs

#print axioms normalized_inverseChi_value
#print axioms inverseChi_threshold_measure
end KiwiLean.S0006

```
