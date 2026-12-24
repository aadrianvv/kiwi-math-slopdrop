import KiwiLean.S0005.FoldLaw

/-! # A Borel decoder for the two spatial coordinates from cosine modes -/
noncomputable section
namespace KiwiLean.S0005.Fold
open MeasureTheory Set
set_option autoImplicit false

abbrev AxisLaw := ProbabilityMeasure (ℝ × ℝ)

def index (i : ℕ × ℕ) : Mode := ⟨i.1+i.2,(i.1:ℤ)-i.2⟩

theorem reflected {w : ℝ → ℂ} (mw : Measurable w) (i : ℕ × ℕ) :
    moments (occupation (fun s => star (w s))) i =
      ∫ t in Icc (0:ℝ) 1, (index i).bar.H (w t) := by
  rw [moment_occupation (show Measurable (fun s => star (w s)) from continuous_star.measurable.comp mw)]
  apply integral_congr_ae
  filter_upwards with t
  rw [Mode.H_bar]
  change harmonic _ _ (star (w t)) = star (harmonic (2*(i.1+i.2)) ((i.1:ℤ)-i.2) (w t))
  simp [harmonic]

theorem mirror_data {w : ℝ → ℂ} (mw : Measurable w) (hw : ContinuousOn w (Icc 0 1)) :
    mirror w ∈ ⋃ n, range (forget n) ∧
    ∀ i : ℕ × ℕ, moments (mirror w) i =
      ((∫ t in Icc (0:ℝ) 1, (index i).H (w t)) +
       (∫ t in Icc (0:ℝ) 1, (index i).bar.H (w t))) / 2 := by
  have a := bounded_occupation mw hw
  have b := bounded_occupation (show Measurable (fun s => star (w s)) from continuous_star.measurable.comp mw) (continuous_star.comp_continuousOn hw)
  refine ⟨blend_bounded a b,fun i => ?_⟩
  rw [mirror,blend_moment a b,moment_occupation mw,reflected mw]
  rfl

theorem decode {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {g : Ω → Y} {W : ℝ → Ω → ℂ}
    (mw : ∀ ω, Measurable (fun t => W t ω))
    (hw : ∀ᵐ ω ∂μ, ContinuousOn (fun t => W t ω) (Icc 0 1))
    (h : ∀ i, Recoverable μ g (fun ω =>
      (Observations.path W).U i ω + (Observations.path W).U i.bar ω)) :
    ∃ D : Y → AxisLaw, @Measurable _ _ _ (borel AxisLaw) D ∧
      ∀ᵐ ω ∂μ, D (g ω) = unitTime.map (fun t => axes (W t ω)) := by
  let : MeasurableSpace PlaneLaw := borel PlaneLaw
  let : MeasurableSpace AxisLaw := borel AxisLaw
  have : BorelSpace PlaneLaw := ⟨rfl⟩
  have : BorelSpace AxisLaw := ⟨rfl⟩
  choose f mf hf using fun i => h (index i)
  obtain ⟨D,m,dec⟩ := plane_decoder
  have j : Measurable (fun y i => f i y / 2) :=
    Measurable.of_eval (fun i => (mf i).div_const _)
  have c : Continuous (fun ν : PlaneLaw => ν.map axes) :=
    ProbabilityMeasure.continuous_map axes_continuous
  refine ⟨_,c.measurable.comp (m.comp j),?_⟩
  filter_upwards [hw,ae_all_iff.mpr hf] with ω cw e
  obtain ⟨b,v⟩ := mirror_data (mw ω) cw
  have eq : (fun i => f i (g ω) / 2) = moments (mirror (fun t => W t ω)) := by
    funext i
    rw [v i,e i]
    rfl
  simp only [Function.comp_apply,eq,dec _ b]
  exact axes_mirror (mw ω)

#print axioms decode
end KiwiLean.S0005.Fold
