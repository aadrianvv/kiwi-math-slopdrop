import KiwiLean.R404.Dec23GPSMarkedPathLaw
import KiwiLean.R404.Dec24GPSLiteralTileState

/-! The *affine* common-uniform coupling on the Euclidean disk clock.
Each site has exactly one switching time. This constructs whole-plane
integer mesh samples in the actual càdlàg space, with its coordinate
sigma-field. This is the affine parametrization in Ahlberg–Steif–Pete,
Appendix A, not the exponential parametrization of GPS Definition 1.2. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory TopologicalSpace Topology GPSMarks
open scoped ENNReal

def switchConfig (s:Site→ℝ) (t:ℝ) : Config := fun z=>decide (s z≤t)

theorem switchConfig_cadlag (s:Site→ℝ) : IsCadlag (switchConfig s) := by
  constructor
  · intro t
    apply tendsto_pi_nhds.2
    intro z
    by_cases h:s z≤t
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with v (hv:v∈Ioi t)
      change decide (s z≤t)=decide (s z≤v)
      simp [h,h.trans hv.le]
    · apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_lt_nhds (lt_of_not_ge h)).filter_mono nhdsWithin_le_nhds] with v hv
      change decide (s z≤t)=decide (s z≤v)
      simp [h,not_le.mpr hv]
  · intro t
    refine ⟨fun z=>decide (s z<t),tendsto_pi_nhds.2 fun z=>?_⟩
    by_cases h:s z<t
    · apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with v hv
      change decide (s z<t)=decide (s z≤v)
      simp [h,hv.le]
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with v (hv:v∈Iio t)
      change decide (s z<t)=decide (s z≤v)
      simp [h,not_le.mpr (hv.trans_le (le_of_not_gt h))]

def affineSwitch (a:ℕ→ℝ) (n:ℕ) (m:Marks) (z:Site) : ℝ := linearTime a (m z) (n+1)

theorem affineSwitch_measurable (a:ℕ→ℝ)(n:ℕ)(z:Site) : Measurable (fun m:Marks=>affineSwitch a n m z) :=
  (((measurable_subtype_coe.comp (measurable_pi_apply z)).sub_const (1/2:ℝ)).mul_const
    (((n+1:ℕ):ℝ)^2)).mul_const (a (n+1))

theorem measurable_switchConfig (a:ℕ→ℝ)(n:ℕ)(t:ℝ) : Measurable (fun m=>switchConfig (affineSwitch a n m) t) := by
  apply Measurable.of_eval
  intro z
  apply measurable_to_bool
  have E:(fun m:Marks=>switchConfig (affineSwitch a n m) t z) ⁻¹' {true} =
      {m:Marks|affineSwitch a n m z≤t}:=by ext m;simp [switchConfig]
  rw [E]
  exact measurableSet_le (affineSwitch_measurable a n z) measurable_const

variable {Z:Type*} [TopologicalSpace Z]
def affineSample (h:Z≃ₜBound)(a:ℕ→ℝ)(n:ℕ)(m:Marks) : GPSMarks.Path Z :=
  ⟨fun t=>h.symm (literalSource.encode n (switchConfig (affineSwitch a n m) t)),
    (switchConfig_cadlag (affineSwitch a n m)).continuous_comp (h.symm.continuous.comp (literalSource.continuous n))⟩

theorem affineSample_measurable [MeasurableSpace Z] [BorelSpace Z] (h:Z≃ₜBound)(a:ℕ→ℝ)(n:ℕ) :
    Measurable (affineSample h a n) :=
  (Measurable.of_eval (fun t=>h.symm.continuous.measurable.comp
    ((literalSource.measurable n).comp (measurable_switchConfig a n t)))).subtype_mk

theorem affineSample_literal (h:Z≃ₜBound)(a:ℕ→ℝ)(n:ℕ)(p:Bias)(ap:0<a (n+1))(m:Marks) :
    h ((affineSample h a n m).val (linearTime a p (n+1)))=literalSource.encode n (configuration p m) := by
  change h (h.symm _) = _
  rw [h.apply_symm_apply]
  apply congrArg (literalSource.encode n)
  funext z
  change decide (linearTime a (m z) (n+1)≤linearTime a p (n+1))=decide (m z≤p)
  unfold linearTime
  have positive : (0:ℝ)<((n+1:ℕ):ℝ)^2 := by positivity
  apply decide_eq_decide.mpr
  simp only [mul_le_mul_iff_left₀ ap,mul_le_mul_iff_left₀ positive,sub_le_sub_iff_right]
  rfl

#print axioms switchConfig_cadlag
#print axioms affineSample_measurable
#print axioms affineSample_literal
end KiwiLean.R404.Triangular.DiskThreshold
