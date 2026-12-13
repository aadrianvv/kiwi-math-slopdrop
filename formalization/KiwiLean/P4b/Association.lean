import KiwiLean.P4b.OrthantEnergy
import KiwiLean.P4b.ShiftBarrier

/-! Positive Gaussian association of two arbitrary finite blocks. The two
lists of coordinates may come from overlapping sets of process times. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι ⊕ κ → ι ⊕ κ → ℝ} {μ : Measure (ι ⊕ κ → ℝ)}

private def pickSide : ι ⊕ κ → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)

private def picker : ((ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ)) →L[ℝ] (ι ⊕ κ → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.proj i).comp (combine (pickSide i) (1-pickSide i))

omit [Fintype ι] [Fintype κ] in
private lemma picker_left (p : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ)) (i : ι) :
    picker p (.inl i) = p.1 (.inl i) := by
  change (1:ℝ) * p.1 (.inl i) + (1-1) * p.2 (.inl i) = _
  ring

omit [Fintype ι] [Fintype κ] in
private lemma picker_right (p : (ι ⊕ κ → ℝ) × (ι ⊕ κ → ℝ)) (j : κ) :
    picker p (.inr j) = p.2 (.inr j) := by
  change (0:ℝ) * p.1 (.inr j) + (1-0) * p.2 (.inr j) = _
  ring

theorem association (h : Centered μ A) (hn : ∀ i j, 0 ≤ A i j) (b : ι → ℝ) (c : κ → ℝ) :
    μ.real {x | ∀ i, x (.inl i) ≤ b i} * μ.real {x | ∀ j, x (.inr j) ≤ c j} ≤
      Orthant id μ (Sum.elim b c) := by
  let := h.gaussian
  let P := @picker ι κ
  have hw : HasGaussianLaw id (μ.prod μ) := IsGaussian.hasGaussianLaw_id
  have hg : HasGaussianLaw P (μ.prod μ) := hw.map_fun P
  let a := @pickSide ι κ
  let B := fun i j ↦ a i*a j*A i j + (1-a i)*(1-a j)*A i j
  have hB : Centered ((μ.prod μ).map P) B :=
    centered_map hg (fun i ↦ h.mix_mean h (a i) (1-a i) i)
      (fun i j ↦ h.mix_covariance h (a i) (1-a i) (a j) (1-a j) i j)
  have he (i) : B i i = A i i := by
    cases i <;> simp [B,a,pickSide]
  have hle (i j) : B i j ≤ A i j := by
    cases i <;> cases j <;> simp [B,a,pickSide,hn]
  have hh := slepian_barrier hB h he hle (Sum.elim b c)
  rw [← orthant_law hg.aemeasurable] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [← measureReal_prod_prod,Orthant]
  apply congrArg (μ.prod μ).real
  ext p
  change ((∀ i, p.1 (.inl i) ≤ b i) ∧ (∀ j, p.2 (.inr j) ≤ c j)) ↔
    ∀ z, picker p z ≤ Sum.elim b c z
  constructor
  · rintro ⟨hl,hr⟩ (i | j)
    · rw [picker_left]; exact hl _
    · rw [picker_right]; exact hr _
  · intro h'
    exact ⟨fun i ↦ (picker_left p i) ▸ h' (.inl i),
      fun j ↦ (picker_right p j) ▸ h' (.inr j)⟩

#print axioms association
end
end KiwiLean.P4b.Gauss
