import KiwiLean.R404.ReservoirCountable

/-! R404 §5: a terminal shell with possibly unbounded finite exterior.
We use countably many observable records, each referring to finitely many
independent hidden masses. We do not assume any truncated volume moment
on this shell, so the estimate has no polynomial minimum factor. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function Finset
open scoped ENNReal Real ProbabilityTheory

namespace KiwiLean.R404

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At each positive-scale frequency a countable exterior record family,
with a certificate stated on the actual conditional laws. The certificate
can be either a one-reservoir gap or a dominated coupling. -/
structure CountableReservoirInputs (good : ℝ → Measure ℕ → Prop)
    (μ : Measure Ω) (S : Set Ω) (V : Ω → ℕ∞)
    (r a d η c s₀ Cmass Cbad : ℝ) : Prop where
  mass_le : μ.real (finiteShell S V) ≤ Cmass * r ^ (-a)
  records : ∀ θ ∈ Icc (-π) π, s₀ < r * |θ| ^ (1 / d) →
    ∃ R : ReservoirPartition μ S V ℕ,
      (∀ i, μ (R.record i) ≠ 0 → ∀ k,
        good θ (Measure.map (R.hiddenMass i k) μ[|R.record i])) ∧
      μ.real (R.badEvent (η * (r * |θ| ^ (1 / d)))) ≤
        Cbad * r ^ (-a) * Real.exp (-(c * (r * |θ| ^ (1 / d))))

theorem countableReservoirInputs_mono {good good' : ℝ → Measure ℕ → Prop}
    (h : ∀ θ ν, good θ ν → good' θ ν) {μ : Measure Ω} {S : Set Ω} {V : Ω → ℕ∞}
    {r a d η c s₀ Cmass Cbad : ℝ}
    (I : CountableReservoirInputs good μ S V r a d η c s₀ Cmass Cbad) :
    CountableReservoirInputs good' μ S V r a d η c s₀ Cmass Cbad := by
  refine ⟨I.mass_le, ?_⟩
  intro θ hθ hthin
  obtain ⟨R, cert, bad⟩ := I.records θ hθ hthin
  exact ⟨R, fun i hi k => h _ _ (cert i hi k), bad⟩

def PhaseIntegralGap (κ θ : ℝ) (ν : Measure ℕ) : Prop :=
  ‖∫ n, latticePhase θ n ∂ν‖ ≤ Real.exp (-κ)

theorem shellFourier_of_countable_reservoir_inputs {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Set Ω} {V : Ω → ℕ∞} (hS : MeasurableSet S) (hV : Measurable V)
    {r a d κ η c s₀ Cmass Cbad : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hη : 0 < η) (hc : 0 < c) (h₁ : 0 ≤ Cmass) (h₂ : 0 ≤ Cbad)
    (inputs : CountableReservoirInputs (PhaseIntegralGap κ) μ S V r a d η c s₀ Cmass Cbad) :
    ShellFourierEnvelope (measuredShellMass μ S V)
      (reservoirPrefactor κ η c s₀ Cmass Cbad * r ^ (-a)) (reservoirRate κ η c) r d := by
  intro θ hθ
  let s := r * |θ| ^ (1 / d)
  let γ := reservoirRate κ η c
  have hs : 0 ≤ s := by unfold s; positivity
  have hγ : 0 < γ := reservoirRate_pos hκ hη hc
  have he : -(γ*r) * |θ| ^ (1/d) = -(γ*s) := by unfold s; ring
  change _ ≤ (reservoirPrefactor κ η c s₀ Cmass Cbad * r ^ (-a)) *
    Real.exp (-(γ*r) * |θ| ^ (1/d))
  rw [he]
  by_cases h : s₀ < s
  · obtain ⟨R, gap, bad⟩ := inputs.records θ hθ h
    have gap' (i : ℕ) (hi : μ (R.record i) ≠ 0) (k : Fin (R.count i)) :
        ‖∫ ω, latticePhase θ (R.hiddenMass i k ω) ∂μ[|R.record i]‖ ≤ Real.exp (-κ) := by
      have hh := gap i hi k
      unfold PhaseIntegralGap at hh
      rwa [integral_map (R.measurable_hidden i k).aemeasurable
        (measurable_of_countable (latticePhase θ)).aestronglyMeasurable] at hh
    have hu := R.countable_shellCharacteristic_le_bad_add hS hV θ hκ.le gap' (η * s)
    refine hu.trans ?_
    have hbad : μ.real (R.badEvent (η*s)) ≤ Cbad * r ^ (-a) * Real.exp (-(γ*s)) := by
      exact bad.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs))) (by positivity))
    have hreach : μ.real (finiteShell S V) * Real.exp (-(κ * (η*s))) ≤
        Cmass * r ^ (-a) * Real.exp (-(γ*s)) := by
      apply mul_le_mul inputs.mass_le _ (Real.exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      rw [← mul_assoc]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hs)
    refine (add_le_add hbad hreach).trans ?_
    calc
      _ = ((Cmass+Cbad) * r ^ (-a)) * Real.exp (-(γ*s)) := by ring
      _ ≤ _ := by
        unfold reservoirPrefactor
        gcongr
        exact le_max_left _ _
  · have hs0 : s ≤ s₀ := le_of_not_gt h
    refine (norm_measuredShellCharacteristic_le_mass hS hV θ).trans (inputs.mass_le.trans ?_)
    calc
      _ = (Cmass * Real.exp (γ*s) * r ^ (-a)) * Real.exp (-(γ*s)) := by
        have hexp : Real.exp (γ*s) * Real.exp (-(γ*s)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc
          _ = (Cmass * r ^ (-a)) * (Real.exp (γ*s) * Real.exp (-(γ*s))) := by rw [hexp, mul_one]
          _ = _ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hs0 hγ.le)) h₁).trans ?_
        exact le_max_right _ _

/-- Terminal radius event: reach r, but finite radius. Finiteness of V
is imposed separately by the measured-shell expectation. -/
def terminalShell (ρ : Ω → ℝ≥0∞) (r : ℝ) : Set Ω :=
  {ω | ENNReal.ofReal r ≤ ρ ω ∧ ρ ω ≠ ⊤}

theorem terminalShell_measurable {ρ : Ω → ℝ≥0∞} (hρ : Measurable ρ) (r : ℝ) :
    MeasurableSet (terminalShell ρ r) :=
  (measurableSet_le measurable_const hρ).inter ((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage hρ).compl

def terminalShellMass (μ : Measure Ω) (ρ : Ω → ℝ≥0∞) (V : Ω → ℕ∞) (r : ℝ) : ℕ → ℝ :=
  measuredShellMass μ (terminalShell ρ r) V

/-- Last-shell assertion of PROOF §5: all fixed lattice differences,
with no tail moment. The proof uses conditioning on genuine countable
exterior records, not an assumption of the final shell estimate. -/
theorem terminalShell_diff_bound {μ : Measure Ω} [IsFiniteMeasure μ]
    {ρ : Ω → ℝ≥0∞} {V : Ω → ℕ∞} (hρ : Measurable ρ) (hV : Measurable V)
    {r a d κ η c s₀ Cmass Cbad : ℝ} (j n : ℕ)
    (hr : 0 < r) (hd : 0 < d) (hκ : 0 < κ) (hη : 0 < η) (hc : 0 < c)
    (h₁ : 0 ≤ Cmass) (h₂ : 0 ≤ Cbad)
    (I : CountableReservoirInputs (PhaseIntegralGap κ) μ (terminalShell ρ r) V r a d η c s₀ Cmass Cbad) :
    |diff j (terminalShellMass μ ρ V r) n| ≤
      fourierConstant d (reservoirRate κ η c) j * reservoirPrefactor κ η c s₀ Cmass Cbad *
        r ^ (-(a + d * (1 + j))) := by
  have hs := terminalShell_measurable hρ r
  let p := terminalShellMass μ ρ V r
  have hpsum : Summable p := measuredShellMass_summable hs hV
  have hpabs : Summable (fun l => |p l|) := by
    have hn (l : ℕ) : 0 ≤ p l := measuredShellMass_nonneg μ (terminalShell ρ r) V l
    simpa only [abs_of_nonneg (hn _)] using hpsum
  have hE := reservoirPrefactor_nonneg (κ := κ) (η := η) (c := c) (s₀ := s₀) h₁ h₂
  have env := shellFourier_of_countable_reservoir_inputs hs hV hr hκ hη hc h₁ h₂ I
  have h := diff_le_of_shellFourier hpabs (mul_nonneg hE (by positivity))
    (reservoirRate_pos hκ hη hc) hr hd env j n
  have he : -a - d * ((j+1 : ℕ) : ℝ) = -(a + d * (1 + j)) := by
    push_cast
    ring
  rwa [← mul_assoc, mul_div_assoc, ← Real.rpow_natCast (r ^ d), ← Real.rpow_mul hr.le,
    ← Real.rpow_sub hr, he] at h

/-- A coupling-level front end to the terminal-shell assertion. There
is a single constant independent of r, μ, θ, and all record counts. -/
theorem uniform_terminalShell_diff_bound_of_couplings
    {a d b C δ η c s₀ Cmass Cbad : ℝ} (j : ℕ)
    (hd : 0 < d) (hb : 0 < b) (hπ : b ≤ π) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hη : 0 < η) (hc : 0 < c) (h₁ : 0 ≤ Cmass) (h₂ : 0 ≤ Cbad) :
    ∃ B > 0, ∀ {μ : Measure Ω} [IsFiniteMeasure μ] {ρ : Ω → ℝ≥0∞} {V : Ω → ℕ∞}
      {r : ℝ}, 0 < r → Measurable ρ → Measurable V →
      CountableReservoirInputs (fun θ ν => PhaseCouplingCertificate ν θ b C δ)
        μ (terminalShell ρ r) V r a d η c s₀ Cmass Cbad →
      ∀ n : ℕ, |diff j (terminalShellMass μ ρ V r) n| ≤ B * r ^ (-(a + d * (1 + j))) := by
  obtain ⟨κ, hκ, hgap⟩ := uniform_measure_phase_gap_of_certificates hb hπ hC hδ
  let B₀ := fourierConstant d (reservoirRate κ η c) j * reservoirPrefactor κ η c s₀ Cmass Cbad
  refine ⟨max 1 B₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro μ _ ρ V r hr hρ hV cert n
  have I := countableReservoirInputs_mono (good' := PhaseIntegralGap κ)
    (fun θ ν h => hgap h) cert
  exact (terminalShell_diff_bound hρ hV j n hr hd hκ hη hc h₁ h₂ I).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms terminalShell_diff_bound
#print axioms uniform_terminalShell_diff_bound_of_couplings

end KiwiLean.R404
