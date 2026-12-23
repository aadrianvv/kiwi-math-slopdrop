import KiwiLean.R404.Dec23CartesianWeakThreshold
import KiwiLean.R404.Dec23GPSStationaryTranslations
/-! Reduction from nine exact Cartesian tests to the horizontal and
vertical tests at the origin.  Different chart parametrizations are
identified only for the true encoded Voronoi configurations.  The
stationarity of the *weak limit* is proved, not assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad MeasureTheory TopologicalSpace ProbabilityTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def horizontalVector (d:ℝ):Plane:=WithLp.toLp 2 ![d,0]
def originBox (v:Bool):Quad Plane:=cartesianBox v 0 0 screenSide screenSide_pos
def slideBox (v:Bool)(d:ℝ):Quad Plane:=pullQuad (translateAmbient (horizontalVector (-d))) (originBox v)
def rawBox (v:Bool)(d:ℝ):Quad Plane:=if v then cartesianBox true 0 d screenSide screenSide_pos
  else cartesianBox false d 0 screenSide screenSide_pos

theorem same_slide_rectangle (v:Bool)(d:ℝ):rectangle (slideBox v d)=rectangle (rawBox v d):=by
  cases v <;> ext z
  · change (0≤-d+z 0 ∧ -d+z 0≤0+screenSide ∧ |(0+z 1)-(0+screenSide)|≤screenSide) ↔
      d≤z 0 ∧ z 0≤d+screenSide ∧ |z 1-(0+screenSide)|≤screenSide
    simp only [zero_add]
    constructor <;> rintro ⟨lo,hi,w⟩ <;> exact ⟨by linarith,by linarith,w⟩
  · change (0≤0+z 1 ∧ 0+z 1≤0+screenSide ∧ |(-d+z 0)-(0+screenSide)|≤screenSide) ↔
      0≤z 1 ∧ z 1≤0+screenSide ∧ |z 0-(d+screenSide)|≤screenSide
    simp only [zero_add]
    rw [show -d+z 0-screenSide=z 0-(d+screenSide) by ring]

theorem same_slide_side (v:Bool)(d:ℝ)(b:Bool):side (slideBox v d) b=side (rawBox v d) b:=by
  cases v <;> ext z
  · change ((-d+z 0)=(if b then 0+screenSide else 0) ∧ |(0+z 1)-(0+screenSide)|≤screenSide) ↔
      (z 0=(if b then d+screenSide else d) ∧ |z 1-(0+screenSide)|≤screenSide)
    cases b
    · change ((-d+z 0)=0 ∧ |(0+z 1)-(0+screenSide)|≤screenSide) ↔ z 0=d ∧ |z 1-(0+screenSide)|≤screenSide
      simp only [zero_add];constructor <;> rintro ⟨a,w⟩ <;> exact ⟨by linarith,w⟩
    · change ((-d+z 0)=0+screenSide ∧ |(0+z 1)-(0+screenSide)|≤screenSide) ↔ z 0=d+screenSide ∧ |z 1-(0+screenSide)|≤screenSide
      simp only [zero_add];constructor <;> rintro ⟨a,w⟩ <;> exact ⟨by linarith,w⟩
  · change ((0+z 1)=(if b then 0+screenSide else 0) ∧ |(-d+z 0)-(0+screenSide)|≤screenSide) ↔
      (z 1=(if b then 0+screenSide else 0) ∧ |z 0-(d+screenSide)|≤screenSide)
    simp only [zero_add]
    rw [show -d+z 0-screenSide=z 0-(d+screenSide) by ring]

def screenV : Fin 5⊕Fin 4→Bool:=Sum.elim (fun _=>true) (fun _=>false)
def screenD : Fin 5⊕Fin 4→ℝ:=Sum.elim (fun i=>(i.val:ℝ)*screenSide) (fun j=>((j.val:ℝ)+1)*screenSide)

theorem true_slide_screen (V:Set Plane)(i:Fin 5⊕Fin 4):
    crossed V (slideBox (screenV i) (screenD i)) ↔ crossed V (screens i):=by
  have E:rawBox (screenV i) (screenD i)=screens i:=by cases i <;> rfl
  rw [←E]
  simp only [crossed,same_slide_rectangle,same_slide_side]

def originPhaseRare (ν:ProbabilityMeasure State):Prop:=
  ∀v:Bool,(ν:Measure State) {s|originBox v∈s.crossed}≤ENNReal.ofReal (1/100:ℝ)

theorem station_moved_bounds {q:ℕ→GPSMarks.Bias}{ν:ProbabilityMeasure State}
    (law:Tendsto (stationLaw q) atTop (𝓝 ν))(rare:originPhaseRare ν)(i:Fin 5⊕Fin 4):
    (ν:Measure State) {s|slideBox (screenV i) (screenD i) ∈ s.crossed} ≤ ENNReal.ofReal (1/100:ℝ):=by
  have Rinf:Tendsto (fun n:ℕ=>(stationR n).val) atTop atTop:=by
    apply tendsto_natCast_atTop_atTop.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (max_eq_left (by exact_mod_cast hn) : max (n:ℝ) 1=n).symm
  let u:=horizontalVector (-(screenD i))
  have sym:=weak_translation_invariance (fun n=>(stationR n).property) Rinf q law u
  let E:Set State:={s|originBox (screenV i)∈s.crossed}
  have me:MeasurableSet E:=(fixed_crossing_closed _).measurableSet
  calc _=(ν:Measure State) (translateState u ⁻¹' E):=rfl
       _=(ν:Measure State) E:=sym.measure_preimage me.nullMeasurableSet
       _≤_:=rare (screenV i)
theorem near_seed_from_two_cartesian (q:ℕ→GPSMarks.Bias){A:ℝ}(Ap:0<A)
    (rate:∀ᶠ n:ℕ in atTop,((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ)≤A)
    {ν:ProbabilityMeasure State}(law:Tendsto (stationLaw q) atTop (𝓝 ν))
    (rare:originPhaseRare ν):Nolin.NearEasySeed:=by
  have individual (i:Fin 5⊕Fin 4):∀ᶠ n:ℕ in atTop,(siteLaw (q n)).real (screenHit (n:ℝ) i)≤1/90:=by
    let E:Set State:={k|slideBox (screenV i) (screenD i)∈k.crossed}
    have closed:IsClosed E:=fixed_crossing_closed _
    have low:=ProbabilityMeasure.limsup_measure_closed_le_of_tendsto law closed
    have slack:ENNReal.ofReal (1/100:ℝ)<ENNReal.ofReal (1/90:ℝ):=(ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    filter_upwards [eventually_lt_of_limsup_lt (low.trans_lt ((station_moved_bounds law rare i).trans_lt slack)),eventually_ge_atTop (1:ℕ)] with n h hn
    have rp:(stationR n).val=(n:ℝ):=max_eq_left (by exact_mod_cast hn)
    have eq: ((stationLaw q n):Measure State) E=(siteLaw (q n)) (screenHit (n:ℝ) i):=by
      change (Measure.map (encode (stationR n).val (stationR n).property) (siteLaw (q n))) E=_
      rw [Measure.map_apply (continuous_encode _ _).measurable closed.measurableSet]
      apply congrArg (siteLaw (q n))
      ext w
      change crossed (⋃ z∈openSites w,tile (stationR n).val z) (slideBox (screenV i) (screenD i)) ↔ _
      rw [rp]
      exact true_slide_screen _ i
    rw [eq] at h
    have real:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le
    rwa [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/90)] at real
  apply Nolin.near_seed_of_one_slice q Ap rate
  filter_upwards [Filter.eventually_all.mpr individual,eventually_ge_atTop (100:ℕ)] with n small big
  exact true_seed_from_nine_bounds (q n) big small

#print axioms true_slide_screen
#print axioms station_moved_bounds
#print axioms near_seed_from_two_cartesian
end KiwiLean.R404.Triangular.GPSPlane