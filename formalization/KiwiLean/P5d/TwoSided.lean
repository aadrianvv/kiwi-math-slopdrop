import KiwiLean.P5d.GapCertificate

/-! Conditional two-sided transfer. Every probabilistic comparison
is proved above; the remaining hypothesis is the purely Gaussian
geometric assertion that the finite lower certificates are sharp. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

private theorem joint_limits {s t : ℕ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hs : ∀ i, 0 < i → 1 ≤ s i) (hm : Monotone s) (hm' : Monotone t)
    (hst : ∀ i, s i ≤ t i) (hl : RateLower (fun j ↦ s (2^j)) γ)
    (hu : RateUpper (fun j ↦ t (2^j)) γ) :
    Tendsto (fun n : ℕ ↦ log (s n) / log n) atTop (𝓝 γ) ∧
    Tendsto (fun n : ℕ ↦ log (t n) / log n) atTop (𝓝 γ) := by
  have hp (m : ℕ) : 1 ≤ s (2^m) := hs _ (by positivity)
  exact ⟨all_horizons_limit hγ hs hm (hu.mono hp (fun _ ↦ hst _)) hl,
    all_horizons_limit hγ (fun i hi ↦ (hs i hi).trans (hst i)) hm'
      hu (hl.mono hp (fun _ ↦ hst _))⟩

theorem WalkIID.expected_limits (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hg : GapComplete B (traceVariance X (P : Measure Ω))) :
    Tendsto (fun n : ℕ ↦ log (expectedStrict P X n) / log n) atTop (𝓝 (gamma B)) ∧
    Tendsto (fun n : ℕ ↦ log (expectedWeak P X n) / log n) atTop (𝓝 (gamma B)) := by
  refine joint_limits (gamma_nonneg B) h.strict_mean_pos h.strict_mean_mono
    ((weak_wordScore d).mean_mono h.measurable) ?_ (h.strict_lower hB hg) (h.weak_rate hB)
  intro n
  exact integral_mono (h.strict_integrable n) (h.weak_integrable n)
    (fun ω ↦ Nat.cast_le.mpr (strict_le_weak n (X ω)))

theorem WalkIID.ae_limits (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hg : GapComplete B (traceVariance X (P : Measure Ω))) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n : ℕ ↦ log (strictLis n (X ω)) / log n) atTop (𝓝 (gamma B)) ∧
      Tendsto (fun n : ℕ ↦ log (weakLis n (X ω)) / log n) atTop (𝓝 (gamma B)) := by
  have he := ae_geometric_upper (Z := fun m ω ↦ weakLis (2^m) (X ω)) (s := b P X)
    (fun m ↦ h.weak_geometric (2^m)) h.b_ge_one
    (fun _ ω ↦ weak_pos (by positivity) (X ω)) (h.weak_rate hB)
  filter_upwards [h.ae_strict_lower hB hg,he] with ω hl hu
  refine joint_limits (s := fun n ↦ (strictLis n (X ω):ℝ))
    (t := fun n ↦ (weakLis n (X ω):ℝ)) (gamma_nonneg B) ?_ ?_ ?_ ?_ hl hu
  · intro i hi
    exact_mod_cast (show 1 ≤ strictLis i (X ω) from strict_nonempty hi _)
  · exact fun _ _ hij ↦ Nat.cast_le.mpr ((strict_wordScore d).mono hij (X ω))
  · exact fun _ _ hij ↦ Nat.cast_le.mpr ((weak_wordScore d).mono hij (X ω))
  · exact fun i ↦ Nat.cast_le.mpr (strict_le_weak i (X ω))

#print axioms WalkIID.expected_limits
#print axioms WalkIID.ae_limits
end
end KiwiLean.P5d
