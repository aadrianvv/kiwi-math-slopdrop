import KiwiLean.R404.Dec23GPSSiteToGrid
import KiwiLean.R404.Dec23GPSGridClockKernel

/-! A single uniform per grid cell drives *all* observation times, including
coincident moving times and time zero. Only the ordinary unmarked cell
masses converge. No continuity of a marked crossing, independence between
different times, or artificial zero-mass convention is imposed. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology Classical
namespace KiwiLean.R404.GPSPoisson
open Triangular.GPSMarks
variable {J L Z:Type*} [Fintype J] [Fintype L] [MeasurableSpace Z] [Nonempty Z]

omit [Nonempty Z] in
theorem moving_turns {K:Type*} {l:Filter K} (M:K→FiniteMeasure Z) (m:FiniteMeasure Z) (E:J→Set Z)
    (mass:∀j,Tendsto (fun n=>(M n:Measure Z).real (E j)) l (𝓝 ((m:Measure Z).real (E j))))
    (T:K→L→Bias) (τ:L→Bias) (time:∀i,Tendsto (fun n=>(T n i:ℝ)) l (𝓝 (τ i:ℝ))):
    ∀ᵐ u ∂Measure.pi (fun _:J=>(volume:Measure Bias)),∀ᶠ n in l,
      allAt (cellTurn (M n) E) (T n) u=allAt (cellTurn m E) τ u:=by
  let p:=fun (v:FiniteMeasure Z) (t:Bias) j=>activatedBias ((v:Measure Z).real (E j)) t measureReal_nonneg t.property.1
  have coord (i:L):∀ᵐu ∂Measure.pi (fun _:J=>(volume:Measure Bias)),∀ᶠ n in l,
      sharedBits (p (M n) (T n i)) u=sharedBits (p m (τ i)) u:=by
    apply shared_eventually
    intro j
    exact tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp ((mass j).mul (time i)).neg)
  filter_upwards [ae_all_iff.mpr coord] with u hu
  filter_upwards [Filter.eventually_all.mpr hu] with n H
  funext ij
  exact congrFun (H ij.2) ij.1

theorem moving_grid_event {l:Filter ℕ} [l.IsCountablyGenerated]
    (M:ℕ→FiniteMeasure Z) (m:FiniteMeasure Z) (E:J→Set Z) (me:∀j,MeasurableSet (E j)) (dis:Pairwise (Disjoint on E))
    (mass:∀j,Tendsto (fun n=>(M n:Measure Z).real (E j)) l (𝓝 ((m:Measure Z).real (E j))))
    (T:ℕ→L→Bias) (τ:L→Bias) (time:∀i,Tendsto (fun n=>(T n i:ℝ)) l (𝓝 (τ i:ℝ)))
    (G:ℕ→Set (J×L→Bool)) (g:Set (J×L→Bool)) (stable:∀ᶠ n in l,G n=g):
    Tendsto (fun n=>(actualCloud (timed (M n))).real ((allAt (cellArrival E) (T n)) ⁻¹' G n)) l
      (𝓝 ((actualCloud (timed m)).real ((allAt (cellArrival E) τ) ⁻¹' g))):=by
  let V:=Measure.pi fun _:J=>(volume:Measure Bias)
  let read (v:FiniteMeasure Z) (t:L→Bias) (B:Set (J×L→Bool)) (u:J→Bias):ℝ:=B.indicator 1 (allAt (cellTurn v E) t u)
  have old (t:L→Bias):Measurable (allAt (cellArrival E) t):=Measurable.of_eval (fun ij=>(measurable_pi_apply ij.1).comp
    (occupancy_meas _ (fun j=>(me j).prod measurableSet_Iic)))
  have after (v:FiniteMeasure Z) (t:L→Bias):Measurable (allAt (cellTurn v E) t):=
    Measurable.of_eval (fun ij=>(measurable_threshold _).comp (measurable_pi_apply ij.1))
  have ev (B:Set (J×L→Bool)):MeasurableSet B:=(Set.to_countable _).measurableSet
  have law (v:FiniteMeasure Z) (t:L→Bias) (B:Set (J×L→Bool)):(actualCloud (timed v)).real ((allAt (cellArrival E) t) ⁻¹' B)=∫u,read v t B u ∂V:=by
    rw [←map_measureReal_apply (old t) (ev B),cell_clock_process v E me dis t,map_measureReal_apply (after v t) (ev B),←integral_indicator_one ((after v t) (ev B))]
    apply integral_congr_ae (Eventually.of_forall (fun u=>?_))
    by_cases ok:allAt (cellTurn v E) t u∈B <;> simp [read,ok,mem_preimage]
  simp_rw [law]
  apply tendsto_integral_filter_of_dominated_convergence (fun _:J→Bias=>(1:ℝ))
  · exact Eventually.of_forall (fun n=>((measurable_const.indicator (ev (G n))).comp (after (M n) (T n))).aestronglyMeasurable)
  · apply Eventually.of_forall;intro n;apply Eventually.of_forall;intro u
    by_cases H:allAt (cellTurn (M n) E) (T n) u∈G n <;> simp [read,H]
  · exact integrable_const 1
  · filter_upwards [moving_turns M m E mass T τ time] with u agree
    apply tendsto_const_nhds.congr'
    filter_upwards [agree,stable] with n vals mask
    simp only [read,vals,mask]

#print axioms moving_turns
#print axioms moving_grid_event
end KiwiLean.R404.GPSPoisson
