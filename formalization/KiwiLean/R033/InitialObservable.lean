import KiwiLean.R033.InitialReplace

/-! Initial observables include all finite cylinder events and normalized
averages of finite observations over auxiliary probability spaces. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

structure InitialObservable (F : FBM.{0} (1/2)) where
  read : DyadicWorld F → ℝ
  length : ℕ
  meas : Measurable read
  bounds : ∀ z, read z ∈ Icc 0 1
  same : ∀ x y, (∀ i < length, x i = y i) → read x = read y

def InitialMark.observable {k : ℕ} {S : Set (DyadicWorld F)} (h : InitialMark F k S) :
    InitialObservable F where
  read := S.indicator (fun _ => 1)
  length := k
  meas := measurable_const.indicator h.1
  bounds := fun z => by by_cases hz : z ∈ S <;> simp [hz]
  same := fun x y he => by
    by_cases hx : x ∈ S
    · simp [hx,(h.2 x y he).mp hx]
    simp [hx,(h.2 x y he).not.mp hx]

theorem InitialObservable.replace (f : InitialObservable F) {k : ℕ} (h : f.length ≤ k)
    (z x : DyadicWorld F) : f.read (initialReplace k z x) = f.read x :=
  f.same _ _ fun _ hi => ite_eq_left (hi.trans_le h)

theorem InitialObservable.integrable (f : InitialObservable F) (W : Measure (DyadicWorld F))
    [IsFiniteMeasure W] : Integrable f.read W :=
  (integrable_const (1:ℝ)).mono' f.meas.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (f.bounds z).1]; exact (f.bounds z).2)

theorem InitialObservable.mean_mem (f : InitialObservable F) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] : (∫ z, f.read z ∂W) ∈ Icc 0 1 := by
  refine ⟨integral_nonneg (fun z => (f.bounds z).1),?_⟩
  simpa using integral_mono (f.integrable W) (integrable_const (1:ℝ)) (fun z => (f.bounds z).2)

def initialCond (F : FBM (1/2)) (W : Measure (DyadicWorld F)) (d : ℕ → ℕ) (L η : ℝ)
    (n : ℕ) := ProbabilityTheory.cond W (symmetricPhysicalEvent F (terminalCut (d n)) L η)

theorem initial_convergence_of_reduction (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ)
    (step : ∀ δ : ℝ, 0 < δ → ∃ c ∈ Ioc (0:ℝ) 1, ∀ f : InitialObservable F,
      ∃ (g : InitialObservable F) (a : ℝ), ∀ᶠ n in atTop,
        let V := initialCond F W d L η n
        |(∫ z, f.read z ∂V) - (a + (1-c) * ∫ z, g.read z ∂V)| ≤ c*δ) :
    InitialMarkLimits F W d L η := by
  intro k S ms X
  let V := initialCond F W d L η
  let p := fun (f : InitialObservable F) n => ∫ z, f.read z ∂V n
  have grow : Tendsto (terminalCut ∘ d) atTop atTop := evenQuarter_tendsto.comp big
  have b (f : InitialObservable F) : ∀ᶠ n in atTop, p f n ∈ Icc 0 1 := by
    filter_upwards [grow.eventually_ge_atTop 2] with n hn
    let : IsProbabilityMeasure (V n) := cond_isProbabilityMeasure
      (symmetricPhysicalEvent_pos F W ind noise hn lp η)
    exact f.mean_mem (V n)
  obtain ⟨v,hv⟩ := finite_test_convergence p b step ms.observable
  refine ⟨v,hv.congr' ?_⟩
  filter_upwards [grow.eventually_ge_atTop 2] with n hn
  let : IsProbabilityMeasure (V n) := cond_isProbabilityMeasure
    (symmetricPhysicalEvent_pos F W ind noise hn lp η)
  change (∫ z, S.indicator (fun _ => (1:ℝ)) z ∂V n) = _
  rw [integral_indicator ms.1,setIntegral_const,smul_eq_mul,mul_one]
  simp only [V,initialCond,Measure.real,cond_apply' ms.1,ENNReal.toReal_mul,ENNReal.toReal_inv,
    div_eq_mul_inv]
  exact mul_comm ..

#print axioms initial_convergence_of_reduction
end KiwiLean.R033
