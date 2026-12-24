import KiwiLean.R404.Dec23CartesianThinSlice
import KiwiLean.R404.Dec23GPSStationPortmanteau
import KiwiLean.R404.Dec23NolinOneTimeExterior
/-! An actual fixed finite family of ordinary Cartesian aspect-two
negative-phase tests at the one-percent threshold. Lattice slices have
a vacant separating column and are independent under the genuine
Bernoulli law, not under a postulated limit law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad MeasureTheory TopologicalSpace ProbabilityTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

private theorem screen_reads (x y:ℤ)(w h:ℕ):
    EventReads (axisRectangle_finite x y w h).toFinset (horizontalRect x y w h):=by
  intro ω ν he
  apply propext
  apply local_horizontalRect
  intro z hz
  exact he ((axisRectangle_finite x y w h).mem_toFinset.mpr hz)

theorem true_seed_from_nine_bounds (p:Icc (0:ℝ) 1){n:ℕ}(hn:100≤n)
    (test:∀i:Fin 5⊕Fin 4,(siteLaw p).real (screenHit (n:ℝ) i) ≤ 1/90):
    Nolin.easyCross p n ≤ 1/100:=by
  let k:=piece n
  let d:ℤ:=(k:ℤ)+1
  let A:=horizontalRect 0 0 k (2*n)
  let B:=horizontalRect d 0 k (2*n)
  have kp:0<k:=by dsimp only [k,piece];omega
  have room:2*k+1≤n:=by dsimp only [k,piece];omega
  have nine:(siteLaw p).real (⋃i:Fin 5⊕Fin 4,screenHit (n:ℝ) i)≤1/10:=by
    calc _≤∑i:Fin 5⊕Fin 4,(siteLaw p).real (screenHit (n:ℝ) i):=measureReal_iUnion_fintype_le _
         _≤∑_i:Fin 5⊕Fin 4,(1/90:ℝ):=Finset.sum_le_sum (fun i _=>test i)
         _=_:=by norm_num
  have smallA:(siteLaw p).real A≤1/10:=(concrete_horizontal_le_screens p hn).trans nine
  have smallB:(siteLaw p).real B≤1/10:=
    (Nolin.horizontal_translate_le p d 0 0 0 k (2*n)).trans smallA
  have pick (x:ℤ)(lo:0≤x)(up:x+(k:ℤ)≤n):horizontalRect 0 0 n (2*n) ⊆ horizontalRect x 0 k (2*n):=by
    rintro ω ⟨l,r,hl,hr,q⟩
    obtain ⟨a,b,ha,hb,v⟩:=q.crosses_coordinate_slab (by omega : x<x+(k:ℤ)) (by omega : l.1≤x) (by omega : x+(k:ℤ)≤r.1)
    refine ⟨a,b,ha,hb,?_⟩
    apply v.mono
    intro z h
    exact ⟨h.1.1,h.2,h.1.2.2⟩
  have sub:horizontalRect 0 0 n (2*n)⊆A∩B:=fun _ h=>⟨pick 0 (by omega) (by omega) h,pick d (by dsimp[d];omega) (by dsimp[d];omega) h⟩
  have off:Disjoint (axisRectangle_finite 0 0 k (2*n)).toFinset (axisRectangle_finite d 0 k (2*n)).toFinset:=by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    have a:z.1≤0+(k:ℤ):=((axisRectangle_finite 0 0 k (2*n)).mem_toFinset.mp ha).1.2
    have b:d≤z.1:=((axisRectangle_finite d 0 k (2*n)).mem_toFinset.mp hb).1.1
    dsimp[d] at b;omega
  apply (measureReal_mono (μ:=siteLaw p) sub (measure_ne_top _ _)).trans
  rw [siteLaw_multiply_of_disjoint_events p off (screen_reads _ _ _ _) (screen_reads _ _ _ _)]
  exact (mul_le_mul smallA smallB measureReal_nonneg (by norm_num)).trans (by norm_num)

def cartesianStationRare (ν:ProbabilityMeasure State):Prop:=
  ∀i:Fin 5⊕Fin 4,(ν:Measure State) {k|screens i∈k.crossed}≤ENNReal.ofReal (1/100:ℝ)

theorem near_seed_from_cartesian_weak (q:ℕ→GPSMarks.Bias){A:ℝ}(Ap:0<A)
    (rate:∀ᶠ n:ℕ in atTop,((critical:ℝ)-(q n:ℝ))*(n:ℝ)^(3/4:ℝ)≤A)
    {ν:ProbabilityMeasure State}(law:Tendsto (stationLaw q) atTop (𝓝 ν))
    (rare:cartesianStationRare ν):Nolin.NearEasySeed:=by
  have individual (i:Fin 5⊕Fin 4):∀ᶠ n:ℕ in atTop,(siteLaw (q n)).real (screenHit (n:ℝ) i)≤1/90:=by
    let E:Set State:={k|screens i∈k.crossed}
    have closed:IsClosed E:=fixed_crossing_closed _
    have low:=ProbabilityMeasure.limsup_measure_closed_le_of_tendsto law closed
    have slack:ENNReal.ofReal (1/100:ℝ)<ENNReal.ofReal (1/90:ℝ):=(ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    filter_upwards [eventually_lt_of_limsup_lt (low.trans_lt ((rare i).trans_lt slack)),eventually_ge_atTop (1:ℕ)] with n h hn
    have rp:(stationR n).val=(n:ℝ):=max_eq_left (by exact_mod_cast hn)
    have eq: ((stationLaw q n):Measure State) E=(siteLaw (q n)) (screenHit (n:ℝ) i):=by
      change (Measure.map (encode (stationR n).val (stationR n).property) (siteLaw (q n))) E=_
      rw [Measure.map_apply (continuous_encode _ _).measurable closed.measurableSet]
      apply congrArg (siteLaw (q n))
      ext w
      change crossed (⋃ z∈openSites w,tile (stationR n).val z) (screens i) ↔ _
      rw [rp]
      rfl
    rw [eq] at h
    have real:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le
    rwa [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/90)] at real
  apply Nolin.near_seed_of_one_slice q Ap rate
  filter_upwards [Filter.eventually_all.mpr individual,eventually_ge_atTop (100:ℕ)] with n small big
  exact true_seed_from_nine_bounds (q n) big small

#print axioms true_seed_from_nine_bounds
#print axioms near_seed_from_cartesian_weak
end KiwiLean.R404.Triangular.GPSPlane