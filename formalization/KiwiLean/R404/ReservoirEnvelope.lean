import KiwiLean.R404.ReservoirRecords

/-! FISHER (3) and PROOF (9) from finite exterior records.
The typed inputs name the shell-mass bound, discovery/exterior
decomposition, one-reservoir gap, and bad-record probability. None of
those are confused with external RSW/BK/one-arm estimates. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function Finset
open scoped ENNReal Real ProbabilityTheory

namespace KiwiLean.R404

variable {Ω : Type*} [MeasurableSpace Ω]

namespace ReservoirPartition

variable {ι : Type*} [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ] {S : Set Ω} {V : Ω → ℕ∞}
    (R : ReservoirPartition μ S V ι)

/-- The bad event is a union of whole records, rather than a query about
hidden volumes after conditioning. -/
def badEvent (B : ℝ) : Set Ω := ⋃ i : {i : ι // (R.count i : ℝ) < B}, R.record i.1

theorem badMass_eq_measureReal_badEvent (B : ℝ) :
    R.badMass B = μ.real (R.badEvent B) := by
  classical
  unfold badEvent badMass
  rw [measureReal_iUnion_fintype (f := fun i : {i : ι // (R.count i : ℝ) < B} => R.record i.1)
    (fun i j h => R.disjoint_record (fun he => h (Subtype.ext he)))
    (fun i => R.measurable_record i.1)]
  simpa using (Finset.sum_subtype_eq_sum_filter (s := (univ : Finset ι))
    (p := fun i : ι => (R.count i : ℝ) < B)
    (fun i => μ.real (R.record i))).symm

end ReservoirPartition

theorem norm_measuredShellCharacteristic_le_mass {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Set Ω} {V : Ω → ℕ∞} (hS : MeasurableSet S) (hV : Measurable V) (θ : ℝ) :
    ‖shellCharacteristic (measuredShellMass μ S V) θ‖ ≤ μ.real (finiteShell S V) := by
  rw [measuredShellCharacteristic_eq hS hV]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [norm_latticePhase])

/-- The non-geometric front end of FISHER §4. The small parameter cutoff
allows using the shell mass alone when the grid has bounded size.

For the triangular percolation proof, the construction of the partition
requires the repo's exterior-determination and rerouting argument;
bad-record control is FISHER (4), built from RSW, BK and the one-arm bound;
the phase gap is the repo's FISHER (7), not itself a published RSW result. -/
structure FiniteReservoirInputs (μ : Measure Ω) (S : Set Ω) (V : Ω → ℕ∞)
    (r a d κ η c s₀ Cmass Cbad : ℝ) : Prop where
  mass_le : μ.real (finiteShell S V) ≤ Cmass * r ^ (-a)
  records : ∀ θ ∈ Icc (-π) π, s₀ < r * |θ| ^ (1 / d) →
    ∃ (m : ℕ) (R : ReservoirPartition μ S V (Fin m)),
      (∀ i, μ (R.record i) ≠ 0 → ∀ k, ‖∫ ω, latticePhase θ (R.hiddenMass i k ω)
        ∂μ[|R.record i]‖ ≤ Real.exp (-κ)) ∧
      μ.real (R.badEvent (η * (r * |θ| ^ (1 / d)))) ≤
        Cbad * r ^ (-a) * Real.exp (-(c * (r * |θ| ^ (1 / d))))

def reservoirRate (κ η c : ℝ) : ℝ := min c (κ * η)

def reservoirPrefactor (κ η c s₀ Cmass Cbad : ℝ) : ℝ :=
  max (Cmass + Cbad) (Cmass * Real.exp (reservoirRate κ η c * s₀))

theorem reservoirRate_pos {κ η c : ℝ} (hκ : 0 < κ) (hη : 0 < η) (hc : 0 < c) :
    0 < reservoirRate κ η c := lt_min hc (mul_pos hκ hη)

theorem reservoirPrefactor_nonneg {κ η c s₀ Cmass Cbad : ℝ} (h₁ : 0 ≤ Cmass) (h₂ : 0 ≤ Cbad) :
    0 ≤ reservoirPrefactor κ η c s₀ Cmass Cbad :=
  (add_nonneg h₁ h₂).trans (le_max_left _ _)

/-- The exponential characteristic bound on the actual unnormalized shell
mass. Large frequencies use the partitions (which may depend on θ),
small scale uses the total mass. -/
theorem shellFourier_of_reservoir_inputs {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Set Ω} {V : Ω → ℕ∞} (hS : MeasurableSet S) (hV : Measurable V)
    {r a d κ η c s₀ Cmass Cbad : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hη : 0 < η) (hc : 0 < c) (h₁ : 0 ≤ Cmass) (h₂ : 0 ≤ Cbad)
    (inputs : FiniteReservoirInputs μ S V r a d κ η c s₀ Cmass Cbad) :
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
  · obtain ⟨m, R, gap, bad⟩ := inputs.records θ hθ h
    have hu := R.shellCharacteristic_le_bad_add hS hV θ hκ.le gap (η * s)
    rw [R.badMass_eq_measureReal_badEvent] at hu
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

/-- Finite-radius shell bound (9) driven by actual conditional products.
There is no assumed envelope on the whole-shell transform. Truncated
moments and geometric certification of the records remain inputs. -/
theorem radialShell_eq9_of_reservoir_inputs {μ : Measure Ω} [IsFiniteMeasure μ]
    {ρ : Ω → ℝ≥0∞} {V : Ω → ℕ∞} (hρ : Measurable ρ) (hV : Measurable V)
    {r a d κ η c s₀ Cmass Cbad S D : ℝ} (j k n : ℕ)
    (hr : 0 < r) (hκ : 0 < κ) (hη : 0 < η) (hc : 0 < c) (hd : 0 < d) (hn : 0 < n)
    (h₁ : 0 ≤ Cmass) (h₂ : 0 ≤ Cbad) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hk : D * ((j+2 : ℕ) : ℝ) ≤ k)
    (inputs : FiniteReservoirInputs μ (radialShell ρ r) V r a d κ η c s₀ Cmass Cbad)
    {Y : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω)
    (dom : ∀ ω ∈ finiteShell (radialShell ρ r) V, ((V ω).toNat : ℝ) ≤ Y ω)
    (hint : Integrable (fun ω => Y ω ^ k) μ)
    (moment : (∫ ω, Y ω ^ k ∂μ) ≤ S * r ^ (-a) * (r ^ d) ^ k) :
    let γ := reservoirRate κ η c
    let E := reservoirPrefactor κ η c s₀ Cmass Cbad
    |diff j (radialShellMass μ ρ V r) n| ≤ shellConstant j
      (fourierConstant d γ j * E) (fourierConstant d γ (j+1) * E) S *
        r ^ (-(a + d * (1 + j))) * min 1 ((r ^ d / (n : ℝ)) ^ D) := by
  dsimp only
  refine radialShell_eq9 hρ hV j k n hr (reservoirRate_pos hκ hη hc) hd hn
    (reservoirPrefactor_nonneg h₁ h₂) hS hD hk ?_ hY dom hint moment
  intro θ hθ
  rw [← measuredShellCharacteristic_eq (radialShell_measurable hρ r) hV]
  exact shellFourier_of_reservoir_inputs (radialShell_measurable hρ r) hV hr hκ hη hc h₁ h₂
    inputs θ hθ

#print axioms shellFourier_of_reservoir_inputs
#print axioms radialShell_eq9_of_reservoir_inputs

end KiwiLean.R404
