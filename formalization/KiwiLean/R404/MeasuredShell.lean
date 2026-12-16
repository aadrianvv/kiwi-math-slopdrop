import KiwiLean.R404.ShellSuppression
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! R404: measured-shell versions of the Fourier and suppression estimates.
The cluster volume is allowed to be infinite. It is not recoded as zero
in the integrals: we restrict the domain explicitly to finite clusters. -/

noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Real

namespace KiwiLean.R404

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Shell restricted to finite cluster volume. -/
def finiteShell (S : Set Ω) (V : Ω → ℕ∞) : Set Ω :=
  S ∩ {ω | V ω ≠ ⊤}

def shellFiber (S : Set Ω) (V : Ω → ℕ∞) (n : ℕ) : Set Ω :=
  S ∩ {ω | V ω = n}

/-- Unnormalized mass of size n in the shell event. -/
def measuredShellMass (μ : Measure Ω) (S : Set Ω) (V : Ω → ℕ∞) (n : ℕ) : ℝ :=
  μ.real (shellFiber S V n)

theorem measuredShellMass_nonneg (μ : Measure Ω) (S : Set Ω) (V : Ω → ℕ∞) (n : ℕ) :
    0 ≤ measuredShellMass μ S V n := measureReal_nonneg

theorem finiteShell_measurable {S : Set Ω} {V : Ω → ℕ∞}
    (hS : MeasurableSet S) (hV : Measurable V) : MeasurableSet (finiteShell S V) :=
  hS.inter ((measurableSet_singleton (⊤ : ℕ∞)).preimage hV).compl

theorem shellFiber_measurable {S : Set Ω} {V : Ω → ℕ∞}
    (hS : MeasurableSet S) (hV : Measurable V) (n : ℕ) : MeasurableSet (shellFiber S V n) :=
  hS.inter ((measurableSet_singleton (n : ℕ∞)).preimage hV)

omit [MeasurableSpace Ω] in
theorem shellFiber_iUnion (S : Set Ω) (V : Ω → ℕ∞) :
    (⋃ n : ℕ, shellFiber S V n) = finiteShell S V := by
  ext ω
  rw [mem_iUnion]
  constructor
  · rintro ⟨n, hS, he⟩
    change V ω = (n : ℕ∞) at he
    exact ⟨hS, show V ω ≠ ⊤ by rw [he]; simp⟩
  · rintro ⟨hS, htop⟩
    exact ⟨(V ω).toNat, hS, (ENat.natCast_toNat_eq_self.mpr htop).symm⟩

omit [MeasurableSpace Ω] in
theorem shellFiber_pairwise (S : Set Ω) (V : Ω → ℕ∞) :
    Pairwise (Disjoint on shellFiber S V) := by
  intro i j hij
  refine disjoint_left.2 fun ω hi hj => hij ?_
  have h : (i : ℕ∞) = (j : ℕ∞) := Eq.trans hi.2.symm hj.2
  exact_mod_cast h

/-- Decompose the expectation of any integrable function of the finite
cluster volume into its discrete shell probabilities. -/
theorem hasSum_measuredShellIntegral {μ : Measure Ω} {S : Set Ω} {V : Ω → ℕ∞}
    (hS : MeasurableSet S) (hV : Measurable V) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {f : ℕ → G}
    (hi : IntegrableOn (fun ω => f (V ω).toNat) (finiteShell S V) μ) :
    HasSum (fun n => measuredShellMass μ S V n • f n)
      (∫ ω in finiteShell S V, f (V ω).toNat ∂μ) := by
  have he (n : ℕ) : (∫ ω in shellFiber S V n, f (V ω).toNat ∂μ) =
      measuredShellMass μ S V n • f n := by
    calc
      _ = ∫ _ω in shellFiber S V n, f n ∂μ := by
        apply setIntegral_congr_fun (shellFiber_measurable hS hV n)
        intro ω hw
        have h : V ω = (n : ℕ∞) := hw.2
        simp only [h, ENat.toNat_natCast]
      _ = _ := by rw [setIntegral_const]; rfl
  rw [← shellFiber_iUnion] at hi ⊢
  simp_rw [← he]
  exact hasSum_integral_iUnion (shellFiber_measurable hS hV) (shellFiber_pairwise S V) hi

theorem measuredShellMass_summable {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Set Ω} {V : Ω → ℕ∞} (hS : MeasurableSet S) (hV : Measurable V) :
    Summable (measuredShellMass μ S V) := by
  have h := (hasSum_measuredShellIntegral (μ := μ) hS hV (f := fun _ => (1 : ℝ))
    (integrable_const 1)).summable
  simpa only [smul_eq_mul, mul_one] using h

/-- The characteristic function of the actual measured shell is exactly
the integral appearing in FISHER (3). There is no conditioning divisor. -/
theorem measuredShellCharacteristic_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Set Ω} {V : Ω → ℕ∞} (hS : MeasurableSet S) (hV : Measurable V) (θ : ℝ) :
    shellCharacteristic (measuredShellMass μ S V) θ =
      ∫ ω in finiteShell S V, latticePhase θ (V ω).toNat ∂μ := by
  have hm : Measurable (fun ω => latticePhase θ (V ω).toNat) :=
    (measurable_of_countable (fun k : ℕ∞ => latticePhase θ k.toNat)).comp hV
  have hi : IntegrableOn (fun ω => latticePhase θ (V ω).toNat) (finiteShell S V) μ :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [norm_latticePhase])
  simpa only [Complex.real_smul, latticePhase, shellCharacteristic] using
    (hasSum_measuredShellIntegral (μ := μ) hS hV (f := latticePhase θ) hi).tsum_eq

/-- A nonnegative truncated count Y dominating V on the shell gives
the discrete moment assumption, with no tail estimate assumed here. -/
theorem shellMoment_of_truncated_moment {μ : Measure Ω} {S : Set Ω} {V : Ω → ℕ∞}
    (hS : MeasurableSet S) (hV : Measurable V) {Y : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω)
    (dom : ∀ ω ∈ finiteShell S V, ((V ω).toNat : ℝ) ≤ Y ω)
    {A M B : ℝ} {k : ℕ} (hI : Integrable (fun ω => Y ω ^ k) μ)
    (bound : (∫ ω, Y ω ^ k ∂μ) ≤ B * A * M ^ k) :
    ShellMoment (measuredShellMass μ S V) A M B k := by
  have hm : Measurable (fun ω => ((V ω).toNat : ℝ) ^ k) :=
    (measurable_of_countable (fun z : ℕ∞ => (z.toNat : ℝ) ^ k)).comp hV
  have hdom : ∀ᵐ ω ∂μ.restrict (finiteShell S V), ((V ω).toNat : ℝ) ^ k ≤ Y ω ^ k := by
    filter_upwards [ae_restrict_mem (finiteShell_measurable hS hV)] with ω hw
    exact pow_le_pow_left₀ (by positivity) (dom ω hw) _
  have hx : IntegrableOn (fun ω => ((V ω).toNat : ℝ) ^ k) (finiteShell S V) μ := by
    refine hI.integrableOn.mono' hm.aestronglyMeasurable ?_
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ ((V _).toNat : ℝ) ^ k)] using hdom
  have h := hasSum_measuredShellIntegral (μ := μ) hS hV (f := fun n => (n : ℝ) ^ k) hx
  have he :
      HasSum (fun n : ℕ => (n : ℝ) ^ k * measuredShellMass μ S V n)
        (∫ ω in finiteShell S V, ((V ω).toNat : ℝ) ^ k ∂μ) := by
    simpa only [smul_eq_mul, mul_comm] using h
  refine ⟨he.summable, ?_⟩
  rw [he.tsum_eq]
  exact (integral_mono_ae hx hI.integrableOn hdom).trans
    ((setIntegral_le_integral hI (Eventually.of_forall fun ω => pow_nonneg (hY ω) _)).trans bound)

/-- The finite-radius shell event in the theorem, with the half-open
convention r ≤ ρ < 2r and extended-real radius. -/
def radialShell (ρ : Ω → ℝ≥0∞) (r : ℝ) : Set Ω :=
  {ω | ENNReal.ofReal r ≤ ρ ω ∧ ρ ω < ENNReal.ofReal (2*r)}

theorem radialShell_measurable {ρ : Ω → ℝ≥0∞} (hρ : Measurable ρ) (r : ℝ) :
    MeasurableSet (radialShell ρ r) :=
  (measurableSet_le measurable_const hρ).inter (measurableSet_lt hρ measurable_const)

def radialShellMass (μ : Measure Ω) (ρ : Ω → ℝ≥0∞) (V : Ω → ℕ∞) (r : ℝ) : ℕ → ℝ :=
  measuredShellMass μ (radialShell ρ r) V

/-- R404 PROOF §5 (9) for actual shell probabilities. The only analytic
hypotheses beyond measurability and finiteness of the measure are the
exponential envelope on the shell expectation and a moment of a
dominating truncated count. No Fourier inversion or forward-difference
estimate is assumed. The envelope is the repo's FISHER (3), not a
published percolation theorem. -/
theorem radialShell_eq9 {μ : Measure Ω} [IsFiniteMeasure μ]
    {ρ : Ω → ℝ≥0∞} {V : Ω → ℕ∞} (hρ : Measurable ρ) (hV : Measurable V)
    {r a c d E S D : ℝ} (j k n : ℕ)
    (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (hn : 0 < n)
    (hE : 0 ≤ E) (hS : 0 ≤ S) (hD : 0 ≤ D) (hk : D * ((j+2 : ℕ) : ℝ) ≤ k)
    (env : ∀ θ ∈ Icc (-π) π,
      ‖∫ ω in finiteShell (radialShell ρ r) V, latticePhase θ (V ω).toNat ∂μ‖ ≤
        (E * r ^ (-a)) * Real.exp (-(c * r) * |θ| ^ (1 / d)))
    {Y : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω)
    (dom : ∀ ω ∈ finiteShell (radialShell ρ r) V, ((V ω).toNat : ℝ) ≤ Y ω)
    (hint : Integrable (fun ω => Y ω ^ k) μ)
    (moment : (∫ ω, Y ω ^ k ∂μ) ≤ S * r ^ (-a) * (r ^ d) ^ k) :
    |diff j (radialShellMass μ ρ V r) n| ≤ shellConstant j
      (fourierConstant d c j * E) (fourierConstant d c (j+1) * E) S *
        r ^ (-(a + d * (1 + j))) * min 1 ((r ^ d / (n : ℝ)) ^ D) := by
  have hs := radialShell_measurable hρ r
  refine shell_eq9 j k n hr hc hd hn hE hS hD hk (measuredShellMass_nonneg _ _ _)
    (measuredShellMass_summable hs hV) ?_ (shellMoment_of_truncated_moment hs hV hY dom hint moment)
  intro θ hθ
  rw [show radialShellMass μ ρ V r = measuredShellMass μ (radialShell ρ r) V from rfl,
    measuredShellCharacteristic_eq hs hV θ]
  exact env θ hθ

#print axioms measuredShellCharacteristic_eq
#print axioms shellMoment_of_truncated_moment
#print axioms radialShell_eq9

end KiwiLean.R404
