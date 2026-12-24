import KiwiLean.P4b.Association
import KiwiLean.P4b.GaussianGrid

/-! Positive association for finite observations of a Gaussian process. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory

variable {ι κ Ω T : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {μ : Measure Ω}

theorem finite_blocks (h : IsGaussianProcess X μ) (hc : ∀ t, ∫ ω, X t ω ∂μ = 0)
    (hn : ∀ t u, 0 ≤ cov[X t,X u;μ])
    (t : ι → T) (u : κ → T) (b : ι → ℝ) (c : κ → ℝ) :
    μ.real {ω | ∀ i, X (t i) ω ≤ b i} * μ.real {ω | ∀ j, X (u j) ω ≤ c j} ≤
      μ.real {ω | (∀ i, X (t i) ω ≤ b i) ∧ (∀ j, X (u j) ω ≤ c j)} := by
  let r := Sum.elim t u
  let Z := fun ω z ↦ X (r z) ω
  have hm : AEMeasurable Z μ := (gaussian_grid h r).aemeasurable
  have hA := centered_grid (K := fun a d ↦ cov[X a,X d;μ]) h hc (fun _ _ ↦ rfl) r
  have he := association hA (fun i j ↦ hn (r i) (r j)) b c
  have hl : MeasurableSet {x : ι ⊕ κ → ℝ | ∀ i, x (.inl i) ≤ b i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply _) measurable_const
  have hr : MeasurableSet {x : ι ⊕ κ → ℝ | ∀ j, x (.inr j) ≤ c j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_pi_apply _) measurable_const
  rw [map_measureReal_apply_of_aemeasurable hm hl,map_measureReal_apply_of_aemeasurable hm hr,
    ← orthant_law hm] at he
  refine he.trans_eq ?_
  unfold Orthant
  apply congrArg μ.real
  ext ω
  change (∀ z, Z ω z ≤ Sum.elim b c z) ↔ _
  constructor
  · intro hw
    exact ⟨fun i ↦ hw (.inl i),fun j ↦ hw (.inr j)⟩
  · rintro ⟨hl,hr⟩ (i | j)
    · exact hl _
    · exact hr _

#print axioms finite_blocks
end KiwiLean.P4b.Gauss
