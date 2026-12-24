import KiwiLean.R404.Dec23IntegerDiskClock
import KiwiLean.R404.Dec23GPSJointTimes
import KiwiLean.R404.Dec23GPSQuadLawFromCrossings
/-! An integer-mesh ordinary nearcritical path input in the literal
Euclidean clock of Ahlberg–Steif–Pete, Appendix to Theorem 2(a).
No continuum area, signed pair law, coupling to the limiting trajectory,
Yao normalization, or real-mesh estimate is assumed. The topology
clauses say exactly ordinary local J1 alignment and absence of fixed
jumps (separate prior data, not a purported native proof of GPS). -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Real MeasureTheory Metric GPSMarks GPSPlane
open scoped ENNReal Topology
def siteBias (x:ℝ):Bias:=⟨max 0 (min 1 (1/2+x)),le_max_left ..,max_le zero_le_one (min_le_left _ _)⟩
def atClock (a:ℕ→ℝ)(n:ℕ)(t:ℝ):Bias:=siteBias (t/((n:ℝ)^2*a n))
theorem atClock_inverse (a:ℕ→ℝ){n:ℕ}(np:0<(n:ℝ))(nz:a n≠0)(p:Bias):atClock a n (linearTime a p n)=p:=by
  apply Subtype.ext
  change max 0 (min 1 (1/2+((p:ℝ)-1/2)*(n:ℝ)^2*a n/((n:ℝ)^2*a n)))=(p:ℝ)
  rw [show ((p:ℝ)-1/2)*(n:ℝ)^2*a n/((n:ℝ)^2*a n)=(p:ℝ)-1/2 by field_simp [np.ne',nz]]
  rw [show 1/2+((p:ℝ)-1/2)=(p:ℝ) by ring,min_eq_right p.property.2,max_eq_right p.property.1]

def originalMarks:ProbabilityMeasure Marks:=⟨markLaw,inferInstance⟩
structure IntegerPathPrior (a:ℕ→ℝ)(T:Type*)[PseudoMetricSpace T][MeasurableSpace T][OpensMeasurableSpace T] where
  eval:T→ℝ→State
  eval_measurable:∀t,Measurable (fun x=>eval x t)
  sample:ℕ→Marks→T
  sample_measurable:∀n,Measurable (sample n)
  literal:∀(n:ℕ)(t:ℝ),∀ᵐ m ∂markLaw,eval (sample n m) t=
    encode (n+1:ℕ) (by exact_mod_cast Nat.zero_lt_succ n) (configuration (atClock a (n+1) t) m)
  limit:ProbabilityMeasure T
  weak:Tendsto (fun n=>originalMarks.map (sample n)) atTop (𝓝 limit)
  no_fixed_jump:∀t,∀ᵐ x ∂(limit:Measure T),ContinuousAt (eval x) t
  align:∀t y,ContinuousAt (eval y) (t-1)→ContinuousAt (eval y) (t+1)→
    ∀x:ℕ→T,Tendsto x atTop (𝓝 y)→∃clocks:ℕ→CofinalJ1.GPSClockWindow t ≃ CofinalJ1.GPSClockWindow t,
    ∀ε>0,∀ᶠ n in atTop,∀s,dist (clocks n s) s<ε ∧ dist (eval (x n) (clocks n s).val) (eval y s.val)<ε

variable {a:ℕ→ℝ}{T:Type*}[PseudoMetricSpace T][MeasurableSpace T][OpensMeasurableSpace T]
def IntegerPathPrior.rounded (J:IntegerPathPrior a T)(R:ℝ):ProbabilityMeasure T:=originalMarks.map (J.sample ⌊R⌋₊)

def IntegerPathPrior.asCofinal (J:IntegerPathPrior a T)(pos:∀ᶠ n:ℕ in atTop,0<a n):
    CofinalJ1.GPSCofinalTrajectoryInput (Traj:=T)
      (fun R _ p=>meshStateLaw (⟨integerRadius R,integerRadius_pos R⟩,p))
      (fun t=>J.limit.map (fun x=>J.eval x t))
      (fun R p=>linearTime a p (integerRadius R)) where
  eval:=J.eval
  measurable_eval:=J.eval_measurable
  mesh:=fun R _=>J.rounded R
  limit:=J.limit
  trajectoryWeak:=fun R _ big=>J.weak.comp (tendsto_nat_floor_atTop.comp big)
  meshSlice:=by
    filter_upwards [integerRadius_diverges.eventually pos] with R nz
    intro _ p _
    let t:=linearTime a p (integerRadius R)
    refine ⟨J.eval_measurable t,?_⟩
    change (markLaw.map (J.sample ⌊R⌋₊)).map (fun x=>J.eval x t)=(siteLaw p).map (encode _ _)
    rw [Measure.map_map (J.eval_measurable t) (J.sample_measurable _),
      ←(measurePreserving_configuration p).map_eq,Measure.map_map (continuous_encode _ _).measurable (measurePreserving_configuration p).measurable]
    apply Measure.map_congr
    have bias:atClock a (⌊R⌋₊+1) t=p:=atClock_inverse a (integerRadius_pos R) nz.ne' p
    filter_upwards [J.literal ⌊R⌋₊ t] with m eq
    exact eq.trans (by rw [bias];rfl)
  limitSlice:=fun t=>⟨J.eval_measurable t,rfl⟩
  continuousAt:=J.no_fixed_jump
  align_window:=J.align

theorem positive_of_sharp {d:ℝ}(dp:0<d)(sharp:Tendsto (fun n:ℕ=>a n*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 d)):
    ∀ᶠ n:ℕ in atTop,0<a n:=by
  filter_upwards [sharp.eventually (eventually_gt_nhds dp)] with n h
  exact pos_of_mul_pos_left h (Real.rpow_nonneg (Nat.cast_nonneg _) _)

#print axioms atClock_inverse
#print axioms IntegerPathPrior.asCofinal
end KiwiLean.R404.Triangular.DiskThreshold