import KiwiLean.R404.Dec23GPSIndependentAnnuli
import KiwiLean.R404.Dec23GPSWildcardAnnulus

/-! Read sets, exact activation-bit intensity and finite annuli, shared by the marked four-arm recurrence and the ordinary five-arm collar price. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def armZone (i : Site) (s t : ℕ) : PairEvent := {p | wildcard i s t p.1 p.2}
def firing (i : Site) : PairEvent := {p | p.2 i=true}

theorem finite_band (i : Site) (s t : ℕ) : (band i s t).Finite := (finite_boxAround i t).subset sdiff_subset

theorem read_band (i : Site) (s t : ℕ) : twoReads (band i s t) (armZone i s t) :=
  fun _ _ e f => wildcard_local e f
theorem read_firing (i : Site) : twoReads {i} (firing i) :=
  fun _ _ _ e => congrArg (·=true) (e (mem_singleton i)) |>.to_iff

theorem site_firing (p q : Bias) (j : Site) : ((siteLaw p).prod (siteLaw q)).real (firing j)=q.val := by
  have meas : MeasurableSet {w:Config|w j=true} := by
    change MeasurableSet ((fun w:Config=>w j) ⁻¹' ({true}:Set Bool))
    exact (measurable_pi_apply j) (measurableSet_singleton true)
  change ((siteLaw p).prod (siteLaw q)).real (Prod.snd ⁻¹' {w:Config|w j=true})=_
  rw [←map_measureReal_apply measurable_snd meas,Measure.map_snd_prod,measure_univ,one_smul]
  change (siteLaw q).real ((fun w=>w j) ⁻¹' ({true}:Set Bool))=_
  rw [←map_measureReal_apply (measurable_pi_apply j) (measurableSet_singleton true),siteLaw,Measure.infinitePi_map_eval,
    bernoulliMeasure_real_apply q (measurableSet_singleton true)]
  simp

#print axioms site_firing
end KiwiLean.R404.Triangular.GPSLocal
