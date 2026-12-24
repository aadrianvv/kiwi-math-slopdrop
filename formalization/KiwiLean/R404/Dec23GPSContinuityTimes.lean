import KiwiLean.R404.Dec23GPSMovingSkeleton
import Mathlib.Topology.Order.Monotone

/-! Every probability law on monotone rational crossing chains gives
positive mass to fixed-time jumps at at most countably many times.
This supplies actual subsequential real-time weak convergence for every
other time and all approaching time sequences, without any GPS prior. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSHereditary

def hasQuad (x : GPSQuad.Quad Plane) (t : ℝ) : Set Chains := {c | x ∈ (after c t).crossed}
theorem meas_hasQuad (x : GPSQuad.Quad Plane) (t : ℝ) : MeasurableSet (hasQuad x t) :=
  (measurable_after t) (GPSQuad.fixed_crossing_closed x).measurableSet
theorem hasQuad_mono (x : GPSQuad.Quad Plane) : Monotone (hasQuad x) := fun _ _ h c hc => after_increasing c h hc

def crossingMass (μ : ProbabilityMeasure Chains) (x : GPSQuad.Quad Plane) (t : ℝ) := (μ:Measure Chains).real (hasQuad x t)
theorem crossingMass_mono (μ : ProbabilityMeasure Chains) (x : GPSQuad.Quad Plane) : Monotone (crossingMass μ x) :=
  fun _ _ h => measureReal_mono (hasQuad_mono x h)

theorem ae_anticipates {μ : ProbabilityMeasure Chains} {x : GPSQuad.Quad Plane} {t : ℝ}
    (ct : ContinuousAt (crossingMass μ x) t) :
    ∀ᵐ c ∂(μ : Measure Chains), x ∈ (after c t).crossed → ∃ s < t, x ∈ (after c s).crossed := by
  let s (n : ℕ) := t-1/((n:ℝ)+1)
  have st (n) : s n < t := by dsimp [s]; exact sub_lt_self _ (by positivity)
  have slim : Tendsto s atTop (𝓝 t) := by simpa [s] using (tendsto_const_nhds (x:=t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  let bad := {c : Chains | ¬ (x ∈ (after c t).crossed → ∃ u < t, x ∈ (after c u).crossed)}
  have bound (n) : (μ:Measure Chains).real bad ≤ crossingMass μ x t-crossingMass μ x (s n) := by
    rw [crossingMass,crossingMass,← measureReal_sdiff (hasQuad_mono x (st n).le) (meas_hasQuad x _)]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro c b
    change ¬ (_ → _) at b
    obtain ⟨hit,no⟩ := not_imp.mp b
    exact ⟨hit,fun pre => no ⟨s n,st n,pre⟩⟩
  have lim : Tendsto (fun n => crossingMass μ x t-crossingMass μ x (s n)) atTop (𝓝 0) := by
    simpa only [sub_self,Function.comp_apply] using (tendsto_const_nhds (x:=crossingMass μ x t)).sub (ct.tendsto.comp slim)
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm (ge_of_tendsto' lim bound) measureReal_nonneg))

theorem countable_fixed_jumps (μ : ProbabilityMeasure Chains) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ t ∉ B, ∀ᵐ c ∂(μ:Measure Chains), ContinuousAt (after c) t := by
  obtain ⟨D,count,dense⟩ := exists_countable_dense (GPSQuad.Quad Plane)
  have : Countable D := count.to_subtype
  let B := ⋃ q : D, {t | ¬ ContinuousAt (crossingMass μ q.val) t}
  have cB : B.Countable := countable_iUnion (fun q => (crossingMass_mono μ q.val).countable_not_continuousAt)
  refine ⟨B,cB,fun t ht => ?_⟩
  have allQ : ∀ᵐ c ∂(μ:Measure Chains), ∀ q : D, q.val ∈ (after c t).crossed →
      ∃ s < t, q.val ∈ (after c s).crossed :=
    ae_all_iff.mpr (fun q => ae_anticipates (by by_contra neg; exact ht (mem_iUnion.mpr ⟨q,neg⟩)))
  filter_upwards [allQ] with c prior
  apply tendsto_state
  · intro x hx
    obtain ⟨q,qt,no⟩ := not_forall.mp (mem_after.not.mp hx) |>.imp (fun q h => not_imp.mp h)
    filter_upwards [eventually_lt_nhds qt] with s hst hc
    exact no (mem_after.mp hc q hst)
  · rintro U op ⟨x,xU,xc⟩
    obtain ⟨y,yU,rx⟩ := mem_closure_iff.mp (Approximating.below_approaches (r:=GPSQuad.Robust) x) U op xU
    obtain ⟨q,qd,qU,qr⟩ := dense.exists_mem_open (op.inter (Approximating.below_open (r:=GPSQuad.Robust) x)) ⟨y,yU,rx⟩
    obtain ⟨s,st,qs⟩ := prior ⟨q,qd⟩ ((after c t).lower qr xc)
    filter_upwards [eventually_gt_nhds st] with u hu
    exact ⟨q,qU,after_increasing c hu.le qs⟩

/-- Single deterministic subsequence for the *entire* rational skeleton,
its associated continuum càdlàg process, and all moving evaluation times
outside one deterministic countable exceptional set. -/
theorem physical_subsequential_process (R r : ℕ → ℝ) (rp : ∀ n, 0<R n) (rr : ∀ n, 0≤r n) :
    ∃ (limit : ProbabilityMeasure Chains) (k : ℕ → ℕ) (B : Set ℝ),
      StrictMono k ∧ B.Countable ∧ Tendsto (fun n => skeletonLaw (R (k n)) (rp _) (r (k n)) (rr _)) atTop (𝓝 limit) ∧
      ∀ t ∉ B, (∀ᵐ c ∂(limit:Measure Chains), ContinuousAt (after c) t) ∧
        ∀ ts : ℕ → ℝ, Tendsto ts atTop (𝓝 t) →
          Tendsto (fun n => sampleStateLaw (R (k n)) (rp _) (r (k n)) (rr _) (ts n)) atTop (𝓝 (limit.map (fun c => after c t))) := by
  obtain ⟨limit,k,mono,weak⟩ := mesh_subsequential_skeleton R r rp rr
  obtain ⟨B,count,nj⟩ := countable_fixed_jumps limit
  exact ⟨limit,k,B,mono,count,weak,fun t ht => ⟨nj t ht,fun _ ltime =>
    weak_skeleton_slice (fun n => rp (k n)) (fun n => rr (k n)) weak ltime (nj t ht)⟩⟩

#print axioms countable_fixed_jumps
#print axioms physical_subsequential_process
end KiwiLean.R404.Triangular.GPSPlane
