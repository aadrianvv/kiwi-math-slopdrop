import KiwiLean.P5d.WalkRecurrence
import KiwiLean.P5d.RateTransfer

/-! The Brownian exponent and the finite-second-moment upper transfer.
The comparison law is a supplied probability measure on continuous
paths satisfying the uniform-grid Brownian increment specifications. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD d}
    {B : ProbabilityMeasure (WalkPath d)}

def gamma (B : ProbabilityMeasure (WalkPath d)) := rateInf (a B)

def expectedWeak (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD d) (n : ℕ) :=
  countMean (P : Measure Ω) (fun ω ↦ weakLis n (X ω))

def expectedStrict (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD d) (n : ℕ) :=
  countMean (P : Measure Ω) (fun ω ↦ strictLis n (X ω))

theorem a_ge_one (B : ProbabilityMeasure (WalkPath d)) (k : ℕ) : 1 ≤ a B k :=
  cellMean_ge_one _ (by positivity)

theorem gamma_nonneg (B : ProbabilityMeasure (WalkPath d)) : 0 ≤ gamma B :=
  rateInf_nonneg (a_ge_one B)

theorem BrownianMesh.windows (hB : BrownianMesh X μ B) : WindowUpper (a B) (a B) := by
  intro k
  apply Eventually.of_forall
  intro m
  refine (hB.cell_recurrence k m).trans ?_
  have h₁ := zero_lt_one.trans_le (a_ge_one B k)
  have h₂ := zero_lt_one.trans_le (a_ge_one B m)
  have hp : 0 ≤ a B k * ((k:ℝ)+1) * a B m := by positivity
  unfold inflated
  linarith only [hp]

theorem BrownianMesh.exponent (hB : BrownianMesh X μ B) :
    Tendsto (fun m : ℕ ↦ logb 2 (a B m) / m) atTop (𝓝 (gamma B)) :=
  hB.windows.tendsto_self (a_ge_one B)

theorem BrownianMesh.ae_cell_upper (hB : BrownianMesh X μ B) :
    ∀ᵐ f ∂(B : Measure (WalkPath d)),
      limsup (fun m : ℕ ↦ logb 2 (dyadic m f) / m) atTop ≤ gamma B := by
  have hh : RateUpper (a B) (gamma B) := fun _ hc ↦ hB.exponent.eventually_lt_const hc
  have he := ae_geometric_upper (Z := fun n ↦ count (2^n))
    (fun n ↦ hB.cell_geometric (by positivity)) (a_ge_one B)
    (fun _ f ↦ count_pos (by positivity) f) hh
  filter_upwards [he] with f hf
  exact hf.limsup_le (fun n ↦ by
    exact_mod_cast (show 1 ≤ count (2^n) f from count_pos (by positivity) f))

theorem WalkIID.weak_rate (h : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B) :
    RateUpper (b P X) (gamma B) := by
  have hw : WindowUpper (a B) (b P X) := by
    intro k
    filter_upwards [h.walk_recurrence hB k] with m hm
    exact hm.trans_eq (by unfold inflated; ring)
  exact fun _ hc ↦ hw.eventually_lt (a_ge_one B) h.b_ge_one hc

theorem RateUpper.mono {s t : ℕ → ℝ} {γ : ℝ} (h : RateUpper s γ)
    (ht : ∀ n, 1 ≤ t n) (hle : ∀ n, t n ≤ s n) : RateUpper t γ := by
  intro c hc
  filter_upwards [h c hc] with n hn
  exact (div_le_div_of_nonneg_right
    (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (zero_lt_one.trans_le (ht n)) (hle n))
    (Nat.cast_nonneg n)).trans_lt hn

theorem strict_pos {n : ℕ} (hn : 0 < n) (x : ℕ → VectorD d) : 0 < strictLis n x := by
  have hs : ({0} : Finset ℕ) ⊆ Finset.range n :=
    Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hn)
  have hc : Chain StrictStep (walk x) {0} := by simp [Chain]
  exact (show 0 < ({0} : Finset ℕ).card by simp).trans_le (le_optimum hs hc)

theorem WalkIID.strict_integrable (h : WalkIID X (P : Measure Ω)) (n : ℕ) :
    Integrable (fun ω ↦ (strictLis n (X ω):ℝ)) (P : Measure Ω) :=
  count_integrable _ (fun ω ↦ (strict_le_weak n _).trans (weak_bound n (X ω)))
    (fun j ↦ ((strict_wordScore d).measurable n j).preimage h.measurable)

theorem WalkIID.expected_upper (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) :
    limsup (fun n : ℕ ↦ log (expectedWeak P X n) / log n) atTop ≤ gamma B ∧
    limsup (fun n : ℕ ↦ log (expectedStrict P X n) / log n) atTop ≤ gamma B := by
  have hw (n : ℕ) (hn : 0 < n) : 1 ≤ expectedWeak P X n :=
    one_le_countMean (fun ω ↦ weak_pos hn (X ω)) (h.weak_integrable n)
  have hs (n : ℕ) (hn : 0 < n) : 1 ≤ expectedStrict P X n :=
    one_le_countMean (fun ω ↦ strict_pos hn (X ω)) (h.strict_integrable n)
  have hm : Monotone (expectedWeak P X) :=
    fun i j hij ↦ integral_mono (h.weak_integrable i) (h.weak_integrable j)
      (fun ω ↦ Nat.cast_le.mpr ((weak_wordScore d).mono hij (X ω)))
  have ht : Monotone (expectedStrict P X) :=
    fun i j hij ↦ integral_mono (h.strict_integrable i) (h.strict_integrable j)
      (fun ω ↦ Nat.cast_le.mpr ((strict_wordScore d).mono hij (X ω)))
  have hle (n : ℕ) : expectedStrict P X n ≤ expectedWeak P X n :=
    integral_mono (h.strict_integrable n) (h.weak_integrable n)
      (fun ω ↦ Nat.cast_le.mpr (strict_le_weak n (X ω)))
  exact ⟨all_horizons_limsup (gamma_nonneg B) hw hm (h.weak_rate hB),
    all_horizons_limsup (gamma_nonneg B) hs ht ((h.weak_rate hB).mono
      (fun _ ↦ hs _ (by positivity)) (fun _ ↦ hle _))⟩

theorem WalkIID.ae_upper (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) :
    ∀ᵐ ω ∂(P : Measure Ω),
      limsup (fun n : ℕ ↦ log (weakLis n (X ω)) / log n) atTop ≤ gamma B ∧
      limsup (fun n : ℕ ↦ log (strictLis n (X ω)) / log n) atTop ≤ gamma B := by
  have he := ae_geometric_upper (Z := fun m ω ↦ weakLis (2^m) (X ω)) (s := b P X)
    (fun m ↦ h.weak_geometric (2^m)) h.b_ge_one
    (fun _ ω ↦ weak_pos (by positivity) (X ω)) (h.weak_rate hB)
  filter_upwards [he] with ω hω
  have hw (n : ℕ) (hn : 0 < n) : (1:ℝ) ≤ weakLis n (X ω) := by
    exact_mod_cast (show 1 ≤ weakLis n (X ω) from weak_pos hn _)
  have hs (n : ℕ) (hn : 0 < n) : (1:ℝ) ≤ strictLis n (X ω) := by
    exact_mod_cast (show 1 ≤ strictLis n (X ω) from strict_pos hn _)
  have hm : Monotone (fun n ↦ (weakLis n (X ω):ℝ)) :=
    fun _ _ hij ↦ Nat.cast_le.mpr ((weak_wordScore d).mono hij (X ω))
  have ht : Monotone (fun n ↦ (strictLis n (X ω):ℝ)) :=
    fun _ _ hij ↦ Nat.cast_le.mpr ((strict_wordScore d).mono hij (X ω))
  exact ⟨all_horizons_limsup (gamma_nonneg B) hw hm hω,
    all_horizons_limsup (gamma_nonneg B) hs ht (hω.mono
      (fun _ ↦ hs _ (by positivity)) (fun _ ↦ Nat.cast_le.mpr (strict_le_weak _ _)))⟩

#print axioms BrownianMesh.exponent
#print axioms BrownianMesh.ae_cell_upper
#print axioms WalkIID.expected_upper
#print axioms WalkIID.ae_upper
end
end KiwiLean.P5d
