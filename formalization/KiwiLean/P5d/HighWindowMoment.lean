import KiwiLean.P5d.HighIndependent

/-! Exact factorization after charging all score to one short run.
The maximizing chain itself is never chosen measurably. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {d n k p M L A : ℕ} {R β : ℝ} {w : Span} {s : Finset ℕ}
    {g : Finset Span} {Ω : Type} [MeasurableSpace Ω]

def moment (X : Ω → ℕ → VectorD d) (μ : Measure Ω) (p n : ℕ) :=
  ∫ ω, (weakLis n (X ω) : ℝ)^p ∂μ

def cost (p M : ℕ) (R : ℝ) (g : Finset Span) (w : Span)
    (X : Ω → ℕ → VectorD d) (ω : Ω) :=
  (((g.card+1:ℕ):ℝ)^p) * (gaps M R g).indicator (fun x ↦ (window M w x:ℝ)^p) (X ω)

variable {X : Ω → ℕ → VectorD d} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem moment_nonneg (X : Ω → ℕ → VectorD d) (μ : Measure Ω) (p n : ℕ) :
    0 ≤ moment X μ p n := integral_nonneg (fun _ ↦ by positivity)

theorem moment_integrable (h : Measurable X) (hp : 0 < p) (n : ℕ) :
    Integrable (fun ω ↦ (weakLis n (X ω):ℝ)^p) μ :=
  integrable_layers (φ := fun k ↦ (k:ℝ)^p) μ
    (fun ω ↦ (weak_wordScore d).bound n (X ω))
    (fun i ↦ ((weak_wordScore d).measurable n i).preimage h) (by simp [hp.ne'])

theorem moment_mono (h : Measurable X) (hp : 0 < p) (hk : k ≤ n) :
    moment X μ p k ≤ moment X μ p n :=
  integral_mono (moment_integrable h hp _) (moment_integrable h hp _)
    (fun ω ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr ((weak_wordScore d).mono hk (X ω))) _)

omit [MeasurableSpace Ω] in
theorem cost_nonneg (p M : ℕ) (R : ℝ) (g : Finset Span) (w : Span)
    (X : Ω → ℕ → VectorD d) (ω : Ω) : 0 ≤ cost p M R g w X ω :=
  mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)

omit [MeasurableSpace Ω] in
theorem cost_eq (p M : ℕ) (R : ℝ) (g : Finset Span) (w : Span)
    (X : Ω → ℕ → VectorD d) (ω : Ω) :
    cost p M R g w X ω = (((g.card+1:ℕ):ℝ)^p) *
      (X ⁻¹' gaps M R g).indicator (fun ω ↦ (window M w (X ω):ℝ)^p) ω := by
  by_cases hh : X ω ∈ gaps M R g
  · have hh' : ω ∈ X ⁻¹' gaps M R g := hh
    rw [cost,Set.indicator_of_mem hh,Set.indicator_of_mem hh']

  · have hh' : ω ∉ X ⁻¹' gaps M R g := hh
    rw [cost,Set.indicator_of_notMem hh,Set.indicator_of_notMem hh']

theorem cost_integrable (h : Measurable X) (hp : 0 < p) (M : ℕ)
    (R : ℝ) (g : Finset Span) (w : Span) : Integrable (cost p M R g w X) μ := by
  rw [show cost p M R g w X = fun ω ↦ (((g.card+1:ℕ):ℝ)^p) *
      (X ⁻¹' gaps M R g).indicator (fun ω ↦ (window M w (X ω):ℝ)^p) ω from
    funext (cost_eq p M R g w X)]
  exact ((moment_integrable ((shift_measurable (w.1*M)).comp h) hp (length M w)).indicator
    ((gaps_measurable M R g).preimage h)).const_mul _

theorem window_moment (h : WalkIID X μ) (hp : 0 < p)
    (hg : Jumps L s g) (hw : Safe A g w) (M : ℕ) (R : ℝ) :
    (∫ ω, cost p M R g w X ω ∂μ) =
      ((g.card:ℝ)+1)^p * (μ.real (X ⁻¹' gaps M R g) * moment X μ p (length M w)) := by
  let D := X ⁻¹' gaps M R g
  let Y (ω : Ω) := window M w (X ω)
  let N := length M w
  have hm (i : ℕ) : MeasurableSet {ω | i ≤ Y ω} :=
    ((weak_wordScore d).measurable N i).preimage ((shift_measurable (w.1*M)).comp h.measurable)
  have he (i : ℕ) : (μ.restrict D).real {ω | i ≤ Y ω} =
      μ.real {ω | i ≤ weakLis N (X ω)} * μ.real D := by
    have hc : LocalEvent N {x : ℕ → VectorD d | i ≤ weakLis N x} :=
      ⟨(weak_wordScore d).measurable N i,fun x y hy ↦
        iff_of_eq (congrArg (i ≤ ·) ((weak_wordScore d).locality hy))⟩
    rw [measureReal_restrict_apply (hm i)]
    exact local_gaps h hc (safe_gaps hg hw M)
  have h₁ := integral_layers (X := Y) (φ := fun j ↦ (j:ℝ)^p) (μ.restrict D)
    (fun ω ↦ (weak_wordScore d).bound N (shiftWord (w.1*M) (X ω))) hm (by simp [hp.ne'])
  have h₂ := integral_layers (φ := fun j ↦ (j:ℝ)^p) μ
    (fun ω ↦ (weak_wordScore d).bound N (X ω))
    (fun i ↦ ((weak_wordScore d).measurable N i).preimage h.measurable) (by simp [hp.ne'])
  simp_rw [cost_eq]
  rw [integral_const_mul,integral_indicator ((gaps_measurable M R g).preimage h.measurable),
    Nat.cast_add,Nat.cast_one]
  congr 1
  change (∫ ω, (Y ω:ℝ)^p ∂μ.restrict D) = μ.real D * moment X μ p N
  rw [h₁,moment,h₂,mul_sum]
  exact sum_congr rfl (fun i _ ↦ by rw [he]; ring)

#print axioms window_moment
end
end KiwiLean.P5d.High
