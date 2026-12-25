import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! A finite-room version of the common critical coupling. Individual
CCK convergence *in probability on one underlying coupling* suffices
for simultaneous, arbitrarily dependent Boolean tests, including open
ports with moving numerical slack. No joint convergence law of extra
painted variables, nor a separately supplied random bijection, is assumed. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Filter Set MeasureTheory
open scoped ENNReal Topology Classical BigOperators

def errors {Ω:Type*} (A B:Set Ω) : Set Ω := (A \ B) ∪ (B \ A)

theorem one_room {Ω X:Type*} [MeasurableSpace Ω] [PseudoEMetricSpace X]
    (μ:Measure Ω) [IsFiniteMeasure μ] (f:ℕ→Ω→X) (g:Ω→X)
    (converges:TendstoInMeasure μ f atTop g)
    (S:X→ℝ) (continuous:Continuous S) (r:ℝ)
    (notTie:∀ᵐ x ∂μ,S (g x)≠r) (limitRead:MeasurableSet {x | S (g x)<r})
    {lo hi:ℕ→ℝ} (low:Tendsto lo atTop (𝓝 r)) (high:Tendsto hi atTop (𝓝 r))
    (raw:ℕ→Set Ω) (me:∀n,MeasurableSet (raw n))
    (mesh:∀ᶠ n in atTop,∀x,(S (f n x)<lo n → x∈raw n) ∧ (x∈raw n → S (f n x)≤hi n)) :
    Tendsto (fun n=>μ.real (errors (raw n) {x|S (g x)<r})) atTop (𝓝 0) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨v,hv,agree⟩:=(converges.comp hu).exists_seq_tendsto_ae
  refine ⟨v,?_⟩
  let A:=fun n=>errors (raw (u (v n))) {x|S (g x)<r}
  have e:∀n,MeasurableSet (A n):=fun n=>
    ((me _).diff limitRead).union (limitRead.diff (me _))
  have along:=hu.comp hv.tendsto_atTop
  have empty:∀ᵐ x ∂μ,∀ᶠ n in atTop,(x∈A n ↔ x∈(∅:Set Ω)):=by
    filter_upwards [agree,notTie] with x hx boundary
    have sc:= (continuous.tendsto _).comp hx
    rcases boundary.lt_or_gt with below|above
    · filter_upwards [sc.eventually_lt (low.comp along) below,along.eventually mesh] with n near ok
      have inside:x∈raw (u (v n)):=(ok x).1 near
      simp [A,errors,inside,below]
    · filter_upwards [(high.comp along).eventually_lt sc above,along.eventually mesh] with n away ok
      have outside:x∉raw (u (v n)):=fun yes=>away.not_ge ((ok x).2 yes)
      simp [A,errors,outside,above.not_gt]
  have z:=tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    MeasurableSet.empty e empty
  have z0:Tendsto (fun n=>μ (A n)) atTop (𝓝 0):=by simpa only [measure_empty] using z
  exact (ENNReal.tendsto_toReal_zero_iff (fun n=>measure_ne_top μ (A n))).mpr z0

/-- All input rooms can see the same sites. Even a nonmonotone classifier
has the same limit if every one of its finitely many primitive reads does. -/
theorem finite_room_formula {Ω I:Type*} [MeasurableSpace Ω] [Fintype I]
    (μ:Measure Ω) [IsFiniteMeasure μ] (raw:ℕ→I→Set Ω) (lim:I→Set Ω)
    (one:∀i,Tendsto (fun n=>μ.real (errors (raw n i) (lim i))) atTop (𝓝 0))
    (accept:(I→Bool)→Prop) :
    Tendsto (fun n=>μ.real (errors {x|accept (fun i=>decide (x∈raw n i))}
      {x|accept (fun i=>decide (x∈lim i))})) atTop (𝓝 0) := by
  have bound(n:ℕ) : μ.real (errors {x|accept (fun i=>decide (x∈raw n i))}
        {x|accept (fun i=>decide (x∈lim i))}) ≤ ∑i,μ.real (errors (raw n i) (lim i)) := by
    apply (measureReal_mono (s₂:=⋃i,errors (raw n i) (lim i)) ?_).trans (measureReal_iUnion_fintype_le _)
    intro x h
    by_contra absent
    have eq: (fun i=>decide (x∈raw n i))=(fun i=>decide (x∈lim i)):=by
      funext i
      have a:x∉errors (raw n i) (lim i):=fun v=>absent (mem_iUnion.mpr ⟨i,v⟩)
      simp only [errors,mem_union,Set.mem_sdiff] at a
      apply Bool.decide_congr
      tauto
    change (accept (fun i=>decide (x∈raw n i)) ∧ ¬accept (fun i=>decide (x∈lim i))) ∨ (accept (fun i=>decide (x∈lim i)) ∧ ¬accept (fun i=>decide (x∈raw n i))) at h
    rw [eq] at h
    tauto
  have scales:Tendsto (fun n=>∑ i,μ.real (errors (raw n i) (lim i))) atTop (𝓝 0):= by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _=>one i)
  exact squeeze_zero (fun _=>measureReal_nonneg) bound scales

#print axioms one_room
#print axioms finite_room_formula
end KiwiLean.R404.GPSRoom
end
