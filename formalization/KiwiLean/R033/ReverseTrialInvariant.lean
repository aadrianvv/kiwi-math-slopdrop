import KiwiLean.R033.ReverseTrialTail

/-! Prefix resampling on the entire reversed half line follows from
finite-window stationarity. Tightening is used only at the receding
end of the old suffix. The fixed compact test uses a fresh proposal. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b
open scoped ENNReal Topology MeasureTheory

variable {m : ℕ}

theorem reverse_trial_invariant_of_gap {s hi : ℝ}
    (obsOf : ProbabilityMeasure ReverseHistory → (ℝ → ℝ) → ℝ → Prop)
    (tail : ∀ {ε : ℝ}, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
      ∀ {P : ProbabilityMeasure ReverseHistory} {f : ℝ → ℝ} {w : ℝ}, R ≤ w → obsOf P f w →
        (P.map (reverseAt m) : Measure C(ℝ,ℝ)).real
          {y | ∀ t ∈ Icc (s-w) (s-R), y t ≤ f t - exp ((t-s)/2)}ᶜ ≤ ε)
    {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r)) {γ : ProbabilityMeasure (ReverseHead m)}
    (small : ∀ᵐ w ∂(γ : Measure (ReverseHead m)), ∃ d : ℝ, w ∈ remotePrefix m s d)
    {P : ℕ → ProbabilityMeasure ReverseHistory} {μ : ProbabilityMeasure ReverseHistory}
    (weak : Tendsto P atTop (𝓝 μ)) {w : ℕ → ℝ} (large : Tendsto w atTop atTop)
    (obs : ∀ᶠ n in atTop, obsOf (P n) (g n) (w n))
    (inv : ∀ n, prefixUpdateKernel (γ : Measure _) (reverseAccept m (Icc (s-w n) hi) (g n)) ∘ₘ
      (P n : Measure _).map (reverseSplit m) = (P n : Measure _).map (reverseSplit m))
    (null : ∀ i : ℕ, (trialLaw μ γ : Measure (ReverseTrial m))
      (frontier (prefixCandidate ⁻¹' reverseAccept m (Icc (s-i) hi) f)) = 0) :
    prefixUpdateKernel (γ : Measure _) (reverseAccept m (Iic hi) f) ∘ₘ
      (μ : Measure _).map (reverseSplit m) = (μ : Measure _).map (reverseSplit m) := by
  let e (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have ep (j) : 0 < e j := by unfold e; positivity
  have ez : Tendsto (fun j => ENNReal.ofReal (e j)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (show Tendsto e atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
  choose i early late using fun j => ((finite_trial_tail_of_gap obsOf tail (hi:=hi) small (ep j)).and
    (limit_trial_tail (trialLaw μ γ : Measure (ReverseTrial m)) s hi f (ep j))).exists
  have mapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ weak
    (reverseSplit_continuous m)
  let A (d : ℝ) := reverseAccept m (Icc (s-d) hi) f
  let D (n : ℕ) := reverseAccept m (Icc (s-w n) hi) (g n)
  let B := reverseAccept m (Iic hi) f
  have mm (d) : MeasurableSet (A d) := (reverseAccept_closed ..).measurableSet
  let : MetricSpace (ReverseHead m) := TopologicalSpace.metrizableSpaceMetric _
  let : MetricSpace ReverseHistory := TopologicalSpace.metrizableSpaceMetric _
  refine truncated_prefix_invariance _ _ γ mapped D (fun j => A (i j)) B
    (fun _ => (reverseAccept_closed ..).measurableSet) (fun _ => mm _) (reverseAccept_closed ..).measurableSet
    inv (fun j => null (i j)) _ _ ez ez ?_ ?_
  · intro j
    filter_upwards [large.eventually_ge_atTop (i j : ℝ),obs,agree (s-i j)] with n bn on ag
    have eq : A (i j) = reverseAccept m (Icc (s-i j) hi) (g n) := by
      ext z
      constructor
      · intro h t ht
        rw [ag ht.1]
        exact h t ht
      · intro h t ht
        rw [← ag ht.1]
        exact h t ht
    rw [eq]
    have sub : D n ⊆ reverseAccept m (Icc (s-i j) hi) (g n) := by
      intro z hz t ht
      exact hz t ⟨(sub_le_sub_left bn _).trans ht.1,ht.2⟩
    rw [sdiff_eq_empty.mpr sub,empty_union]
    exact early j (g n) bn on
  · intro j
    have sub : B ⊆ A (i j) := fun _ hz t ht => hz t ht.2
    rw [sdiff_eq_empty.mpr sub,union_empty]
    exact late j

theorem reverse_trial_invariant (F : FBM.{0} (1/2)) {s hi : ℝ}
    {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r)) {γ : ProbabilityMeasure (ReverseHead m)}
    (small : ∀ᵐ w ∂(γ : Measure (ReverseHead m)), ∃ d : ℝ, w ∈ remotePrefix m s d)
    {P : ℕ → ProbabilityMeasure ReverseHistory} {μ : ProbabilityMeasure ReverseHistory}
    (weak : Tendsto P atTop (𝓝 μ)) {w : ℕ → ℝ} (large : Tendsto w atTop atTop)
    (obs : ∀ᶠ n in atTop, Nonempty (ReverseObservation F ((P n).map (reverseAt m))
      s (g n) (fun y t => y t) (w n)))
    (inv : ∀ n, prefixUpdateKernel (γ : Measure _) (reverseAccept m (Icc (s-w n) hi) (g n)) ∘ₘ
      (P n : Measure _).map (reverseSplit m) = (P n : Measure _).map (reverseSplit m))
    (null : ∀ i : ℕ, (trialLaw μ γ : Measure (ReverseTrial m))
      (frontier (prefixCandidate ⁻¹' reverseAccept m (Icc (s-i) hi) f)) = 0) :
    prefixUpdateKernel (γ : Measure _) (reverseAccept m (Iic hi) f) ∘ₘ
      (μ : Measure _).map (reverseSplit m) = (μ : Measure _).map (reverseSplit m) := by
  apply reverse_trial_invariant_of_gap (fun P f w =>
    Nonempty (ReverseObservation F (P.map (reverseAt m)) s f (fun y t => y t) w))
    _ agree small weak large obs inv null
  intro δ hp
  obtain ⟨R,rp,gap⟩ := reverse_far_gap F hp
  exact ⟨R,rp,fun b o => gap b (fun _ => by fun_prop) o.some⟩

#print axioms reverse_trial_invariant
end KiwiLean.R033
