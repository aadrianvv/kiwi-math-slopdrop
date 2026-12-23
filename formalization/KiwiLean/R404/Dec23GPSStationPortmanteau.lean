import KiwiLean.R404.Dec23GPSActualEasyStation
import KiwiLean.R404.Dec23NolinOneTimeExterior
import KiwiLean.R404.Dec23GPSQuadLawFromCrossings
import Mathlib.MeasureTheory.Measure.Portmanteau
/-! An upper closed-set Portmanteau argument suffices: the limiting
fixed crossing does NOT need a continuity-set assumption, and only
one time and one quad, not a phase diagram, is read. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def stationEvent : Set State := {k|easyStation∈k.crossed}
def stationR (n:ℕ) : {x:ℝ//0<x} := ⟨max (n:ℝ) 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩
def stationLaw (q:ℕ→GPSMarks.Bias)(n:ℕ) : ProbabilityMeasure State:=meshStateLaw (stationR n,q n)

theorem measured_easy_of_weak_station (q:ℕ→GPSMarks.Bias) {μ:ProbabilityMeasure State}
    (law:Tendsto (stationLaw q) atTop (𝓝 μ))
    (rare:(μ:Measure State) stationEvent<ENNReal.ofReal (1/100:ℝ)) :
    ∀ᶠ n:ℕ in atTop,Nolin.easyCross (q n) n≤1/100 := by
  have closed:IsClosed stationEvent:=fixed_crossing_closed easyStation
  have low:=ProbabilityMeasure.limsup_measure_closed_le_of_tendsto law closed
  filter_upwards [eventually_lt_of_limsup_lt (low.trans_lt rare),eventually_ge_atTop (1:ℕ)] with n h hn
  have rp:(stationR n).val=(n:ℝ):=max_eq_left (by exact_mod_cast hn)
  have eq: ((stationLaw q n):Measure State) stationEvent =
      (siteLaw (q n)) {ω|crossed (⋃ z∈openSites ω,tile (n:ℝ) z) easyStation} := by
    change (Measure.map (encode (stationR n).val (stationR n).property) (siteLaw (q n))) stationEvent = _
    rw [Measure.map_apply (continuous_encode _ _).measurable closed.measurableSet]
    apply congrArg (siteLaw (q n))
    ext w
    change crossed (⋃ z∈openSites w,tile (stationR n).val z) easyStation ↔ _
    rw [rp]
    rfl
  rw [eq] at h
  have real:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le
  rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/100)] at real
  exact (easy_le_station (q n) hn).trans real

theorem exterior_from_one_weak_station (q:ℕ→GPSMarks.Bias) {A:ℝ}(Ap:0<A)
    (rate:∀ᶠ n:ℕ in atTop,((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ)≤A)
    {μ:ProbabilityMeasure State}(law:Tendsto (stationLaw q) atTop (𝓝 μ))
    (rare:(μ:Measure State) stationEvent<ENNReal.ofReal (1/100:ℝ)) : OffCriticalCrossingDecay :=
  Nolin.outside_decay_from_one_measured_scale (Nolin.near_seed_of_one_slice q Ap rate
    (measured_easy_of_weak_station q law rare))

#print axioms measured_easy_of_weak_station
#print axioms exterior_from_one_weak_station
end KiwiLean.R404.Triangular.GPSPlane