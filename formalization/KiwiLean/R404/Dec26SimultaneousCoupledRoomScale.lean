import KiwiLean.R404.Dec26OrdinaryCanonicalRawLaw
import KiwiLean.R404.Dec26JointAdaptiveOpenPorts

/-! A strengthening of the ordinary enclosure dilation argument: the
common scale is fixed once for a COUNTABLE family, before its observers,
tolerances, or potential conditioning event. It returns measure-algebra
Cauchy indicators on the specified ordinary lattice field rather than
their unweighted marginal probabilities. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical
variable {Ω I:Type*}[MeasurableSpace Ω][Countable I]

private theorem open_slope_window {M t s:ℝ}(h:Admissible M t s):
    ∃ρ:ℝ,0<ρ ∧ ∀u:ℝ,s-ρ<u→u<s+ρ→Admissible M t u:=by
  have C:Continuous (fun u:ℝ=>M*u+t):=by fun_prop
  have g:∀ᶠu in 𝓝 s,1/2<u:=isOpen_Ioi.mem_nhds h.1
  have w:∀ᶠu in 𝓝 s,M*u+t∈Ioo 0 (1/8:ℝ):=C.continuousAt (isOpen_Ioo.mem_nhds h.2)
  obtain ⟨r,rp,yr⟩:=Metric.mem_nhds_iff.mp (g.and w)
  refine ⟨r,rp,fun u lu ru=>yr ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith only [lu,ru]

theorem common_coupled_open_dilation (μ:Measure Ω)[IsProbabilityMeasure μ](F:ℕ→Ω→Config)
    (mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))(Q:I→Query)(src:∀i,RoomProvider μ F (Q i)):
    ∃s∈Ioo (3/4:ℝ) 1,∀i,∀h:ℝ,0<h→∃q:ℝ,0<q ∧ q<h ∧
     eventCauchy μ (fun n=>F n ⁻¹' (Q i).openAt q q (subMesh s n)):=by
  choose M _ slope using fun i=>slope_exists (Q i)
  choose t p density mono bound prices using fun i=>
    local_spectra (src i) (fun n=>(mp n).measurable) (M i) (slope i)
  let J:=I×RationalInterval
  let width (s:ℝ)(j:J):=(M j.1*s+t j.1 j.2)/s
  let A (s:ℝ)(j:J)(n:ℕ):Set Ω:=F n ⁻¹' (Q j.1).openAt (width s j) (width s j) (subMesh s n)
  obtain ⟨s,range,good⟩:=regular_dilation_reads μ A
    (fun j s=>Admissible (M j.1) (t j.1 j.2) s) (fun j=>p j.1 j.2)
    (fun j=>mono _ _) (fun j=>bound _ _) (show (3:ℝ)/4<1 by norm_num) (by
      intro s range j hs
      obtain ⟨ρ,rp,win⟩:=open_slope_window hs
      refine ⟨ρ,rp,?_⟩
      intro a b la as' sb ub
      have ha:=win a la (as'.trans (by linarith only [rp]))
      have hb:=win b ((show s-ρ<s by linarith only [rp]).trans sb) ub
      obtain ⟨L,U,B,ref,Lp,Up,fit⟩:=rational_raw_bracket (src j.1) mp (slope j.1) hs
        range.2.le ha hb as' sb
      exact ⟨L,U,B,ref,(prices j.1 j.2 a ha).congr (fun n=>(Lp n).symm),
        (prices j.1 j.2 b hb).congr (fun n=>(Up n).symm),fit⟩)
  have sp:0<s:=by linarith only [range.1]
  have fraction:1/2<s:=by linarith only [range.1]
  refine ⟨s,range,?_⟩
  intro i h hp
  let e:=min (s*h) (1/8:ℝ)
  obtain ⟨j,pos,small⟩:=density i (M i*s) e (lt_min (mul_pos sp hp) (by norm_num))
  have select:Admissible (M i) (t i j) s:=⟨fraction,pos,(small.trans_le (min_le_right ..))⟩
  refine ⟨width s (i,j),div_pos pos sp,(div_lt_iff₀ sp).mpr ?_,good (i,j) select⟩
  simpa only [mul_comm h s] using small.trans_le (min_le_left (s*h) (1/8:ℝ))

theorem common_coupled_sharp_dilation (μ:Measure Ω)[IsProbabilityMeasure μ](F:ℕ→Ω→Config)
    (mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))(Q:I→Query)(src:∀i,RoomProvider μ F (Q i)):
    ∃s∈Ioo (3/4:ℝ) 1,∀i,eventCauchy μ (fun n=>F n ⁻¹' (Q i).hit (subMesh s n)):=by
  obtain ⟨s,range,wide⟩:=common_coupled_open_dilation μ F mp Q src
  have sp:0<s:=by linarith only [range.1]
  have big:Tendsto (subMesh s) atTop atTop:=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop sp)
  refine ⟨s,range,?_⟩
  intro i
  apply eventCauchy_approx μ
  intro ε pos
  obtain ⟨m,quiet,tall⟩:=((small_envelope (Q i) pos).and (eventually_gt_atTop (0:ℕ))).exists
  have mp':0<(m:ℝ):=by exact_mod_cast tall
  obtain ⟨w,wp,wm,good⟩:=wide i (1/(m:ℝ)) (by positivity)
  refine ⟨fun n=>F n ⁻¹' (Q i).openAt w w (subMesh s n),good,?_⟩
  filter_upwards [big.eventually quiet] with n small
  let k:=subMesh s n
  have mA:MeasurableSet ((Q i).hit k):=measurable_colourCross ..
  have mB:MeasurableSet ((Q i).openAt w w k):=measurable_colourCross ..
  have me:MeasurableSet (errors ((Q i).hit k) ((Q i).openAt w w k)):=(mA.diff mB).union (mB.diff mA)
  change μ.real (F n ⁻¹' errors ((Q i).hit k) ((Q i).openAt w w k))≤ε
  rw [(mp n).measureReal_preimage me.nullMeasurableSet]
  apply (measureReal_mono (s₂:=(Q i).envelope m k) ?_).trans small.le
  intro x diff
  by_contra safe
  have agree:=every_adaptive_open_read (Q i) m k x safe (Q i).colour wp wm.le wp wm.le
  rcases diff with ⟨yes,no⟩|⟨yes,no⟩
  · exact no (agree.mpr yes)
  exact no (agree.mp yes)

#print axioms common_coupled_open_dilation
#print axioms common_coupled_sharp_dilation
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
