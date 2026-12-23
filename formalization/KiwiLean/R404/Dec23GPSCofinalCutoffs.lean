import KiwiLean.R404.Dec23GPSLimitFromCutoffs
import KiwiLean.R404.Dec23GPSCalibration

/-! No limiting law and no path-space GPS oracle: the state-scale cutoff
estimate and each finite-cutoff convergence construct a *single* state law
at each real clock time. The joint fine-mesh/time filter is nontrivial at
every time, certified by actual inverse-physical-bias sequences. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSMarks

theorem rawBias_interior (r t : ℝ) (hr : 0 ≤ r) : rawBias r t ∈ Ioo (0:ℝ) 1 := by
  unfold rawBias
  split_ifs with h
  · have le := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr h.le)
    exact ⟨by positivity,by linarith⟩
  · have le := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr (not_lt.mp h)))
    have pos := Real.exp_pos (-(r*t))
    exact ⟨by linarith,by linarith⟩

theorem signedLogTime_rawBias {r : ℝ} (hr : 0 < r) (t : ℝ) :
    signedLogTime r (rawBias r t) = t := by
  rw [← timeOfBias_eq_signedLogTime]
  by_cases ht : t < 0
  · have expLT := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hr ht)
    rw [rawBias,ite_eq_left ht,timeOfBias,ite_eq_left (show Real.exp (r*t)/2 < 1/2 by linarith)]
    rw [show 2*(Real.exp (r*t)/2)=Real.exp (r*t) by ring,Real.log_exp]
    field_simp
  · have expLE := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le (not_lt.mp ht)))
    rw [rawBias,ite_eq_right ht,timeOfBias,ite_eq_right (show ¬ 1-Real.exp (-(r*t))/2 < 1/2 by linarith)]
    rw [show 2*(1-(1-Real.exp (-(r*t))/2)) = Real.exp (-(r*t)) by ring,Real.log_exp]
    field_simp

abbrev Mesh := {R : ℝ // 0 < R} × Bias

def approaching (rate : ℝ → ℝ) (τ : ℝ) : Filter Mesh :=
  comap (fun x : Mesh => x.1.val) atTop ⊓
  comap (fun x : Mesh => signedLogTime (rate x.1.val) x.2.val) (𝓝 τ) ⊓
  principal {x : Mesh | x.2.val ∈ Ioo (0:ℝ) 1}

theorem tendsto_approaching {rate : ℝ → ℝ} {τ : ℝ} {R : ℕ → ℝ}
    (hR : ∀ n, 0 < R n) (p : ℕ → Bias) (Rinf : Tendsto R atTop atTop)
    (time : Tendsto (fun n => signedLogTime (rate (R n)) (p n)) atTop (𝓝 τ))
    (inside : ∀ᶠ n in atTop, (p n:ℝ) ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => ((⟨R n,hR n⟩,p n) : Mesh)) atTop (approaching rate τ) :=
  tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨tendsto_comap_iff.mpr Rinf, tendsto_comap_iff.mpr time⟩,
    tendsto_principal.mpr inside⟩

theorem approaching_neBot {rate : ℝ → ℝ} (h : ∀ᶠ R in atTop, 0 < rate R) (τ : ℝ) :
    NeBot (approaching rate τ) := by
  let R (n : ℕ) : ℝ := n+1
  have pos (n) : 0 < R n := by dsimp [R]; positivity
  have infR : Tendsto R atTop atTop := tendsto_atTop_mono (fun n => by dsimp [R]; linarith)
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  let p n := biasAt (max (rate (R n)) 0) (le_max_right _ _) τ
  apply (tendsto_approaching pos p infR _ (Eventually.of_forall fun n =>
    rawBias_interior _ _ (le_max_right _ _))).neBot
  apply tendsto_const_nhds.congr'
  filter_upwards [infR.eventually h] with n hn
  change τ = signedLogTime (rate (R n)) (rawBias (max (rate (R n)) 0) τ)
  rw [max_eq_left hn.le, signedLogTime_rawBias hn]

/-- Every mesh sequence and every independently chosen sequence of interior
biases whose times approach τ gives the same state law. All quantification
over evaluation clocks is inside the result rather than supplied as a prior. -/
theorem exists_physical_state_laws {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompactSpace X] {rate : ℝ → ℝ} (hpos : ∀ᶠ R in atTop, 0 < rate R)
    (states : Mesh → ProbabilityMeasure X)
    (cutoffs : ∀ τ, ∀ δ > (0:ℝ), ∃ (q : Mesh → ProbabilityMeasure X) (v : ProbabilityMeasure X),
      Tendsto q (approaching rate τ) (𝓝 v) ∧ ∀ᶠ x in approaching rate τ, GPSCutoff.CoupledWithin (states x) (q x) δ) :
    ∃ law : ℝ → ProbabilityMeasure X, ∀ τ (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (p : ℕ → Bias),
      Tendsto R atTop atTop → Tendsto (fun n => signedLogTime (rate (R n)) (p n)) atTop (𝓝 τ) →
      (∀ᶠ n in atTop, (p n:ℝ) ∈ Ioo (0:ℝ) 1) →
      Tendsto (fun n => states ((⟨R n,hR n⟩,p n) : Mesh)) atTop (𝓝 (law τ)) := by
  have existence (τ : ℝ) : ∃ v, Tendsto states (approaching rate τ) (𝓝 v) := by
    have := approaching_neBot hpos τ
    exact GPSCutoff.exists_weak_limit_of_coupled_cutoffs _ _ (cutoffs τ)
  choose law weak using existence
  exact ⟨law,fun τ _ hR p infR t inside => (weak τ).comp (tendsto_approaching hR p infR t inside)⟩

#print axioms signedLogTime_rawBias
#print axioms approaching_neBot
#print axioms exists_physical_state_laws
end KiwiLean.R404.Triangular.GPSMarks
