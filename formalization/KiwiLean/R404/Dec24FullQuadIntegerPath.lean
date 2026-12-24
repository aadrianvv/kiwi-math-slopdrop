import KiwiLean.R404.Dec24PhysicalEmbeddedPair
/-! Read literal critical/signed common-label lattice states from the
published-type integer near-critical trajectory on the original full
embedded-quad space, not from a strengthened theorem on our native state.
The external hypotheses say ordinary unmarked local J1 convergence,
evaluation at continuity times, and one critical arm normalization.
Their deep percolation content is not being re-proved in this module. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Real TopologicalSpace MeasureTheory GPSMarks GPSPlane KiwiLean.R398.Arm
open scoped ENNReal Topology
variable [MetrizableSpace Full]
local instance ssPathStateMetric : MetricSpace Full := TopologicalSpace.metrizableSpaceMetric Full
variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
structure FullIntegerPathPrior (a : ℕ → ℝ) (T : Type*) [PseudoMetricSpace T]
    [MeasurableSpace T] [OpensMeasurableSpace T] where
  eval : T → ℝ → Full
  eval_measurable : ∀ t, Measurable (fun x=>eval x t)
  sample : ℕ → Marks → T
  sample_measurable : ∀ n, Measurable (sample n)
  literal : ∀ (n : ℕ) (p : Bias), 0<a (n+1) → ∀ᵐ m ∂markLaw, eval (sample n m) (linearTime a p (n+1)) =
    fullEncode (n+1:ℕ) (by exact_mod_cast Nat.zero_lt_succ n) (configuration p m)
  limit : ProbabilityMeasure T
  weak : Tendsto (fun n=>originalMarks.map (sample n)) atTop (𝓝 limit)
  no_fixed_jump : ∀ t, ∀ᵐ x ∂(limit:Measure T), ContinuousAt (eval x) t
  align : ∀ t y, ContinuousAt (eval y) (t-1) → ContinuousAt (eval y) (t+1) →
    ∀ x : ℕ → T, Tendsto x atTop (𝓝 y) → ∃ clocks : ℕ → CofinalJ1.GPSClockWindow t ≃ CofinalJ1.GPSClockWindow t,
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ s, dist (clocks n s) s < ε ∧ dist (eval (x n) (clocks n s).val) (eval y s.val) < ε
variable {a : ℕ → ℝ}

theorem FullIntegerPathPrior.pair_times (J : FullIntegerPathPrior a T)
    {k : ℕ → ℕ} (cof : Tendsto k atTop atTop) {s t : ℕ → ℝ} {a₀ b₀ : ℝ}
    (sa : Tendsto s atTop (𝓝 a₀)) (tb : Tendsto t atTop (𝓝 b₀)) :
    Tendsto (fun n=>(originalMarks.map (J.sample (k n))).map (fun x=>(J.eval x (s n),J.eval x (t n))))
      atTop (𝓝 (J.limit.map (fun x=>(J.eval x a₀,J.eval x b₀)))) := by
  let f := fun n (x:T)=>(J.eval x (s n),J.eval x (t n))
  let F := fun x:T=>(J.eval x a₀,J.eval x b₀)
  let good := fun (v:ℝ) (y:T)=>ContinuousAt (J.eval y) v ∧ ContinuousAt (J.eval y) (v-1) ∧ ContinuousAt (J.eval y) (v+1)
  have ga (v:ℝ) : ∀ᵐ y ∂(J.limit:Measure T), good v y := by
    filter_upwards [J.no_fixed_jump v,J.no_fixed_jump (v-1),J.no_fixed_jump (v+1)] with y h h₁ h₂
    exact ⟨h,h₁,h₂⟩
  let bad : Set T := {y|¬(good a₀ y ∧ good b₀ y)}
  have null : (J.limit:Measure T) bad=0 := ae_iff.mp ((ga a₀).and (ga b₀))
  apply tendsto_probabilityMeasure_of_varying_map (J.weak.comp cof) f F
    (fun n=>⟨(J.eval_measurable (s n)).prodMk (J.eval_measurable (t n)),rfl⟩)
    ⟨(J.eval_measurable a₀).prodMk (J.eval_measurable b₀),rfl⟩ bad null
  intro l x y incr conv ok
  have gy: good a₀ y ∧ good b₀ y := not_not.mp ok
  have single {w:ℕ→ℝ} {v:ℝ} (toV:Tendsto w atTop (𝓝 v)) (atV:good v y) :
      Tendsto (fun n=>J.eval (x n) (w (l n))) atTop (𝓝 (J.eval y v)) := by
    obtain ⟨clk,near⟩ := J.align v y atV.2.1 atV.2.2 x conv
    exact CofinalJ1.tendsto_varying_gps_absolute_clock (fun n=>J.eval (x n)) (J.eval y) clk (toV.comp incr) atV.1 near
  exact (single sa gy.1).prodMk_nhds (single tb gy.2)

theorem FullIntegerPathPrior.common_marks (J : FullIntegerPathPrior a T) (r : ℝ) (p q : Bias)
    (ap : 0 < a (integerRadius r)) :
    (originalMarks.map (J.sample ⌊r⌋₊)).map (fun x=>(J.eval x (linearTime a p (integerRadius r)),
      J.eval x (linearTime a q (integerRadius r)))) = fullPairOfStates (integerRadius r) (integerRadius_pos r) p q := by
  apply Subtype.ext
  let s := linearTime a p (integerRadius r)
  let t := linearTime a q (integerRadius r)
  have meas : Measurable (fun x=>(J.eval x s,J.eval x t)) := (J.eval_measurable s).prodMk (J.eval_measurable t)
  change (markLaw.map (J.sample ⌊r⌋₊)).map (fun x=>(J.eval x s,J.eval x t)) = (markLaw.map (setPair p q)).map (fullEncodeTwo _ _)
  rw [Measure.map_map meas (J.sample_measurable _),Measure.map_map (continuous_fullEncodeTwo _ _).measurable (measurable_setPair p q)]
  apply Measure.map_congr
  filter_upwards [J.literal ⌊r⌋₊ p ap,J.literal ⌊r⌋₊ q ap] with m first last
  exact Prod.ext first last

theorem critical_signed_pair_from_full_integer_path (J : FullIntegerPathPrior a T) {d : ℝ} (dp : 0 < d)
    (sharp : Tendsto (fun n : ℕ => a n * (n:ℝ)^(5/4:ℝ)) atTop (𝓝 d)) (t : ℝ) :
    ∃ m : ProbabilityMeasure (State × State), ∀ (R : ℕ → ℝ) (rp : ∀ i, 0 < R i),
      Tendsto R atTop atTop → Tendsto (fun i=>pairOfStates (R i) (rp i) critical (nearCriticalProbability t (R i))) atTop (𝓝 m) := by
  apply real_pair_from_full_integer t (J.limit.map (fun x=>(J.eval x 0,J.eval x (t*d))))
  apply tendsto_of_seq_tendsto
  intro R big
  have zero : Tendsto (fun i=>linearTime a critical (integerRadius (R i))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun i=>by simp [linearTime,critical])
  have H := J.pair_times (tendsto_nat_floor_atTop.comp big) zero ((disk_time sharp t).comp big)
  apply H.congr'
  filter_upwards [(integerRadius_diverges.comp big).eventually (positive_of_sharp dp sharp)] with i hi
  exact J.common_marks _ _ _ hi

/-- Use the paper's bounded-width Euclidean arm rim itself, without
identifying distinct finite-mesh disk, face and square four-arm events. -/
theorem critical_signed_pair_from_full_integer_path_at_disk_mask {U:ℝ→Set Site} {C d:ℝ}
    (J:FullIntegerPathPrior (fun n=>Clock.weight (U n)) T) (ds:Clock.DiskInput U C d) (t:ℝ) :
    ∃ m : ProbabilityMeasure (State × State), ∀ (R : ℕ → ℝ) (rp : ∀ i, 0 < R i),
      Tendsto R atTop atTop → Tendsto (fun i=>pairOfStates (R i) (rp i) critical
        (nearCriticalProbability t (R i))) atTop (𝓝 m) :=
  critical_signed_pair_from_full_integer_path J ds.positive (ds.asymptotic.comp tendsto_natCast_atTop_atTop) t

#print axioms critical_signed_pair_from_full_integer_path_at_disk_mask
#print axioms critical_signed_pair_from_full_integer_path
end KiwiLean.R404.Triangular.DiskThreshold
