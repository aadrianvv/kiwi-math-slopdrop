import KiwiLean.P5d.GapTransfer
import KiwiLean.P5d.ExponentUpper
import KiwiLean.P5d.RateLower

/-! A finite law-dependent certificate for a strict lower exponent.
The certificate is phrased entirely in joint Gaussian grid probabilities,
the trace, and a finite number of arithmetic parameters. Establishing
arbitrarily sharp certificates is a separate geometric problem. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)} {c : ℝ}

def Certified (B : ProbabilityMeasure (WalkPath d)) (V c : ℝ) : Prop :=
  ∃ (m K J w : ℕ) (u p : ℝ), 0 < K ∧ 0 < J ∧ 0 < w ∧ 0 < u ∧ 0 < p ∧
    (m+1)*J ≤ 2^w ∧ 2*V ≤ ((m:ℝ)+1)*u^2 ∧
    p + ((m:ℝ)+1)*(3/4:ℝ)^J < gapSurplus B m K u ∧ c < logb 2 (p*K/2)/w

def GapComplete (B : ProbabilityMeasure (WalkPath d)) (V : ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → c < gamma B → Certified B V c

theorem WalkIID.strict_mean_pos (h : WalkIID X (P : Measure Ω))
    (n : ℕ) (hn : 0 < n) : 1 ≤ expectedStrict P X n :=
  (strict_wordScore d).mean_pos h.measurable (strict_nonempty hn)

theorem WalkIID.strict_mean_mono (h : WalkIID X (P : Measure Ω)) :
    Monotone (expectedStrict P X) :=
  (strict_wordScore d).mean_mono h.measurable

theorem WalkIID.certified_rate (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hc : Certified B (traceVariance X (P : Measure Ω)) c) :
    ∀ᶠ n in atTop, c < rate (fun m ↦ expectedStrict P X (2^m)) n := by
  obtain ⟨m,K,J,w,u,p,hK,hJ,hw,hu,hp,hsize,hv,hg,hr⟩ := hc
  apply rate_lower_fixed (fun _ ↦ h.strict_mean_pos _ (by positivity)) hw
    (by positivity : 0 < p*K/2) _ hr
  have ht : Tendsto (fun n : ℕ ↦ (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (h.gap_mean hB hJ hu hv hg)] with n hn
  have hl : (m+1)*(J*2^n) ≤ 2^(w+n) := by
    rw [← Nat.mul_assoc,pow_add]
    exact Nat.mul_le_mul_right _ hsize
  change p*K/2 * expectedStrict P X (2^n) ≤ expectedStrict P X (2^(w+n))
  have he : p*K/2 * expectedStrict P X (2^n) = p*K * (expectedStrict P X (2^n) / 2) := by ring
  rw [he]
  exact hn.trans (h.strict_mean_mono hl)

theorem WalkIID.strict_lower (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hg : GapComplete B (traceVariance X (P : Measure Ω))) :
    RateLower (fun m ↦ expectedStrict P X (2^m)) (gamma B) := by
  intro c hc
  by_cases hn : c < 0
  · exact Eventually.of_forall (fun n ↦ hn.trans_le
      (div_nonneg (logb_nonneg (by norm_num : (1:ℝ) < 2)
        (h.strict_mean_pos _ (by positivity : 0 < (2:ℕ)^n))) (Nat.cast_nonneg _)))
  exact h.certified_rate hB (hg c (le_of_not_gt hn) hc)

theorem WalkIID.ae_strict_lower (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hg : GapComplete B (traceVariance X (P : Measure Ω))) :
    ∀ᵐ ω ∂(P : Measure Ω), RateLower (fun m ↦ (strictLis (2^m) (X ω):ℝ)) (gamma B) := by
  filter_upwards [h.ae_strict] with ω hω
  apply (h.strict_lower hB hg).polynomial
    (fun _ ↦ h.strict_mean_pos _ (by positivity))
    (fun m ↦ by exact_mod_cast (show 1 ≤ strictLis (2^m) (X ω) from strict_nonempty (by positivity) _))
  filter_upwards [hω,eventually_gt_atTop 0] with m hm hmp
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hmp
  have hc : (⌈6 * log (m:ℝ)⌉₊:ℝ) < 6*log (m:ℝ)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (log_nonneg h₁))
  exact hm.1.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hc,h₁,log_le_sub_one_of_pos (zero_lt_one.trans_le h₁)] :
      8*(⌈6 * log (m:ℝ)⌉₊:ℝ) ≤ 56*(m:ℝ)) (Nat.cast_nonneg _))

#print axioms WalkIID.certified_rate
#print axioms WalkIID.ae_strict_lower
end
end KiwiLean.P5d
