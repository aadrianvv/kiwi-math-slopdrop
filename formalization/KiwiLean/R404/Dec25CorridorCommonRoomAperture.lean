import KiwiLean.R404.Dec25CorridorFixedAperture
import KiwiLean.R404.Dec25CorridorSandwichCauchy

/-! On one common coupling use only the ordinary unlabelled CCK theorem
for each of countably many *fixed* lower and upper domains. Their
marginal similarity laws (not independent cluster samples) suffice.
This eliminates the need for a matching theorem on the actual moving
digitization or any joint coupling of the homothetic continuum bags. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory TopologicalSpace
open KiwiLean.R404.GPSRoom
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

private theorem countable_regular {Ω I:Type*}[MeasurableSpace Ω][Countable I]
    (μ:Measure Ω)[SFinite μ](f:I→Ω→ℝ)(mf:∀i,Measurable (f i)){h:ℝ}(p:0<h):
    ∃q∈Ioo 0 h,∀i,∀ᵐx ∂μ,f i x≠q:=by
  let B:=fun i=>{r:ℝ|0<μ {ω|f i ω=r}}
  have count:(⋃i,B i).Countable:=Set.countable_iUnion fun i=>Measure.countable_meas_level_set_pos (mf i)
  have miss:¬Ioo 0 h⊆⋃i,B i:=fun hi=>p.not_ge (Cardinal.Real.Ioo_countable_iff.mp (count.mono hi))
  obtain ⟨q,hq,avoid⟩:=Set.not_subset.mp miss
  refine ⟨q,hq,fun i=>ae_iff.mpr ?_⟩
  have n:μ {ω|f i ω=q}=0:=by
    by_contra nz;exact avoid (Set.mem_iUnion.mpr ⟨i,pos_iff_ne_zero.mpr nz⟩)
  simpa only [not_not] using n

theorem moving_aperture_from_fixed_rooms {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mf:∀n,Measurable (F n))(D:ℕ→Set Site)(R:ℕ→ℝ)
    (col:Bool)(a b:Bool→ℝ×ℝ){g h:ℝ}(gp:0<g)(hp:0<h)
    (gap:AxisGap (a false) (b false) (a true) (b true) g)
    (V:Bool→ℕ→ℕ→Set Site)(fv:∀j i n,(V j i n).Finite)
    (cut:Bool→ℕ→ℝ)(small:∀j i,cut j i≤g/4)
    (fit:∀i,∀ᶠ n in atTop,V false i n ⊆ D n ∧ D n ⊆ V true i n)
    (ctr:ℝ×ℝ)(s:Bool→ℕ→ℝ)(hs:∀j,Tendsto (s j) atTop (𝓝 1))
    (K:Ω→CartesianEnsemble)(mk:Measurable K)
    (B:Bool→ℕ→Ω→CartesianEnsemble)(mb:∀j i,Measurable (B j i))
    (sim:∀j i,Measure.map (B j i) μ = Measure.map (fun x=>imageBag ctr (s j i) (K x)) μ)
    (matchLaw:∀j i (e:ℝ),0<e→Tendsto (fun n=>μ {ω|¬matched
      (finiteColourBag (R n) (V j i n) (fv j i n) (F n ω) col (cut j i)) (B j i ω) e}) atTop (𝓝 0)):
    ∃q:ℝ,0<q ∧ q<h ∧ eventCauchy μ (fun n=>F n ⁻¹' apertureRead (R n) (D n) col a b q):=by
  let f:=rectScore a b
  have cf:Continuous f:=continuous_rectScore a b
  let index:Option (Bool×ℕ)→Ω→ℝ
    | none => fun x=>f (K x)
    | some ji =>fun x=>f (B ji.1 ji.2 x)
  have mi:∀i,Measurable (index i):=by
    rintro (_|⟨j,i⟩)
    · exact cf.measurable.comp mk
    · exact cf.measurable.comp (mb j i)
  obtain ⟨q,⟨qp,qb⟩,good⟩:=countable_regular μ index mi (lt_min hp (lt_min (show 0<g/4 by linarith) zero_lt_one))
  have smallQ:=lt_min_iff.mp qb;have more:=lt_min_iff.mp smallQ.2
  refine ⟨q,qp,smallQ.1,?_⟩
  let e (j:Bool)(i n:ℕ):=F n ⁻¹' apertureRead (R n) (V j i n) col a b q
  have cov (j:Bool)(i:ℕ):Measurable (fun x=>imageBag ctr (s j i) (K x)):=
    (continuous_imageBag ctr).measurable.comp (measurable_const.prodMk mk)
  have mset:MeasurableSet {v|f v<q}:=measurableSet_lt cf.measurable measurable_const
  have mass (j:Bool)(i:ℕ):μ.real {x|f (B j i x)<q}=μ.real {x|f (imageBag ctr (s j i) (K x))<q}:=by
    change (μ ((B j i) ⁻¹' {v|f v<q})).toReal=(μ ((fun x=>imageBag ctr (s j i) (K x)) ⁻¹' {v|f v<q})).toReal
    rw [←Measure.map_apply (mb j i) mset,sim j i,Measure.map_apply (cov j i) mset]
  have laws (j:Bool)(i:ℕ):Tendsto (fun n=>μ.real (errors (e j i n) {x|f (B j i x)<q})) atTop (𝓝 0):=
    fixed_aperture_from_matching μ F mf (V j i) (fv j i) R col a b gap qp more.1 more.2.le
      (small j i) (B j i) (mb j i) (good (some (j,i))) (matchLaw j i)
  apply cauchy_from_fixed_similarities μ _ (e false) (e true) (B false) (B true) ctr K f cf
    (s false) (s true) (hs false) (hs true) q (good none) (mset.preimage mk)
    (fun i=>mset.preimage (cov true i)) (fun i=>mset.preimage (cov false i)) (mass false)
    (mass true) (laws false) (laws true)
  intro i;filter_upwards [fit i] with n order
  exact ⟨(measurable_apertureRead ..).preimage (mf n),preimage_mono (apertureRead_mono _ order.1 ..),
    preimage_mono (apertureRead_mono _ order.2 ..)⟩

#print axioms moving_aperture_from_fixed_rooms
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

