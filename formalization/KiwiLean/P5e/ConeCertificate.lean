import KiwiLean.P5e.ConeGapTransfer
import KiwiLean.P5e.ConeWalkUpper

/-! A single strict-gap certificate gives a strict exponent inequality
and a lower bound for all walk horizons. Arbitrarily sharp certificates
are an explicit, separate hypothesis for identification of the limits. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory Filter Real KiwiLean.P5d KiwiLean.P5e.Squash
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}
    {K : Set (VectorD d)} {v : VectorD d} {c : ℝ}

def Certificate (K : Set (VectorD d)) (v : VectorD d)
    (B : ProbabilityMeasure (WalkPath d)) (V c : ℝ) : Prop :=
  ∃ (m R J w : ℕ) (u p : ℝ), 0 < R ∧ 0 < J ∧ 0 < w ∧ 0 < u ∧ 0 < p ∧
    (m+1)*J ≤ 2^w ∧ 2*V ≤ ((m:ℝ)+1)*u^2 ∧
    p + ((m:ℝ)+1)*(3/4:ℝ)^J < surplus K v B m R u ∧ c < logb 2 (p*R/2)/w

def Sharp (K : Set (VectorD d)) (B : ProbabilityMeasure (WalkPath d)) (V : ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → c < exponent K B → ∃ v, AdmitsUnit K v ∧ Certificate K v B V c

theorem certificate_lower (hk : Pointed K) (hv : AdmitsUnit K v)
    (h : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B)
    (hc : Certificate K v B (traceVariance X (P : Measure Ω)) c) :
    ∃ r > c, RateLower (fun m ↦ meanLis (interior K) P X (2^m)) r := by
  obtain ⟨m,R,J,w,u,p,hR,hJ,hw,hu,hp,hsize,hcut,hg,hr⟩ := hc
  have hi : MeasurableSet (interior K) := isOpen_interior.measurableSet
  refine ⟨_,hr,?_⟩
  intro b hb
  apply rate_lower_fixed (fun _ ↦ mean_ge_one h hi _ (by positivity)) hw
    (by positivity : 0 < p*R/2) _ hb
  have ht : Tendsto (fun n : ℕ ↦ (2:ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (gap_mean hk hv h hB hJ hu hcut hg)] with n hn
  have hl : (m+1)*(J*2^n) ≤ 2^(w+n) := by
    rw [← Nat.mul_assoc,pow_add]
    exact Nat.mul_le_mul_right _ hsize
  change p*R/2 * meanLis (interior K) P X (2^n) ≤ meanLis (interior K) P X (2^(w+n))
  rw [show p*R/2 * meanLis (interior K) P X (2^n) =
    p*R * (meanLis (interior K) P X (2^n) / 2) by ring]
  exact hn.trans (mean_mono h hi hl)

theorem certificate_exponent (hk : Pointed K) (hv : AdmitsUnit K v)
    (h : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B)
    (hc : Certificate K v B (traceVariance X (P : Measure Ω)) c) :
    c < exponent K B := by
  obtain ⟨r,hcr,hl⟩ := certificate_lower hk hv h hB hc
  have hi : MeasurableSet (interior K) := isOpen_interior.measurableSet
  have hu : RateUpper (fun m ↦ meanLis (interior K) P X (2^m)) (exponent K B) :=
    (weak_rate hk h hB).mono (fun _ ↦ mean_ge_one h hi _ (by positivity))
      (fun _ ↦ mean_le h hi hk.closed.measurableSet interior_subset _)
  by_contra! hle
  obtain ⟨b,hb,hb'⟩ := exists_between hcr
  obtain ⟨n,hn,hn'⟩ := ((hl b hb').and (hu b (hle.trans_lt hb))).exists
  exact hn.not_ge hn'.le

theorem strict_lower (hk : Pointed K)
    (h : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B)
    (hg : Sharp K B (traceVariance X (P : Measure Ω))) :
    RateLower (fun m ↦ meanLis (interior K) P X (2^m)) (exponent K B) := by
  intro b hb
  by_cases hn : b < 0
  · have hi : MeasurableSet (interior K) := isOpen_interior.measurableSet
    exact Eventually.of_forall (fun n ↦ hn.trans_le
      (div_nonneg (logb_nonneg (by norm_num : (1:ℝ) < 2)
        (mean_ge_one h hi _ (by positivity : 0 < (2:ℕ)^n))) (Nat.cast_nonneg _)))
  obtain ⟨v,hv,hc⟩ := hg b (le_of_not_gt hn) hb
  obtain ⟨_,hb',hl⟩ := certificate_lower hk hv h hB hc
  exact hl _ hb'

theorem limits_of_sharp (hk : Pointed K)
    (h : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B)
    (hg : Sharp K B (traceVariance X (P : Measure Ω))) :
    Tendsto (fun n : ℕ ↦ log (meanLis (interior K) P X n) / log n) atTop (𝓝 (exponent K B)) ∧
    Tendsto (fun n : ℕ ↦ log (meanLis K P X n) / log n) atTop (𝓝 (exponent K B)) ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n : ℕ ↦ log (lis (interior K) n (X ω)) / log n) atTop (𝓝 (exponent K B)) ∧
      Tendsto (fun n : ℕ ↦ log (lis K n (X ω)) / log n) atTop (𝓝 (exponent K B)) :=
  limits_of_strict_rate hk h hB (strict_lower hk h hB hg)

#print axioms certificate_exponent
#print axioms limits_of_sharp
end
end KiwiLean.P5e.KOrder