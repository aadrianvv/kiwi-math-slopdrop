import KiwiLean.R033.NegativeCompactError
import KiwiLean.R033.PhysicalCompactCluster

/-! For every fixed symmetric barrier, convergence of finite-prefix
probabilities and a vanishing interior error suffice for the literal
negative-degree test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem limit_by_outer_bounds (p : ℕ → ℝ)
    (bounds : ∀ ε : ℝ, 0 < ε → ∃ (q : ℕ → ℝ) (b : ℝ),
      Tendsto q atTop (𝓝 b) ∧ ∀ᶠ n in atTop, p n ≤ q n ∧ q n ≤ p n + ε) :
    ∃ b : ℝ, Tendsto p atTop (𝓝 b) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  have hp : 0 < ε/4 := by positivity
  obtain ⟨q,b,u,v⟩ := bounds (ε/4) hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 (v.and (Metric.tendsto_nhds.mp u _ hp))
  refine ⟨N,fun i hi j hj => ?_⟩
  obtain ⟨⟨a,c⟩,s⟩ := hN i hi
  obtain ⟨⟨e,f⟩,t⟩ := hN j hj
  rw [Real.dist_eq,abs_lt] at s t ⊢
  constructor <;> linarith

theorem negative_limit_of_compacts (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] {d : ℕ → ℕ} (big : Tendsto d atTop atTop)
    (even : ∀ n, Even (d n)) (L η : ℝ)
    (interior : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ J : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      Even n → (terminalConditional F W L η n).real (physicalInteriorTest F n J)ᶜ ≤ ε)
    (compact : ∀ {r K : ℝ}, 0 < r → r < 1 → 0 ≤ K → ∃ p : ℝ,
      Tendsto (fun n => (terminalConditional F W L η (d n)).real
        (physicalTerminalTest F (d n) K ∩ physicalSmallTest F (d n) r)) atTop (𝓝 p)) :
    ∃ p : ℝ, Tendsto (fun n => (terminalConditional F W L η (d n)).real
      (physicalTerminalWord F (d n) ⁻¹' negativeDegree (d n))) atTop (𝓝 p) := by
  apply limit_by_outer_bounds
  intro ε ep
  obtain ⟨J,g⟩ := (interior ep).exists
  let r := exp (-1/(2*exp J))
  have r1 : r < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  obtain ⟨p,hp⟩ := compact (exp_pos _) r1 (exp_pos J).le
  refine ⟨_,p,hp,?_⟩
  filter_upwards [big.eventually g] with n hn
  let V := terminalConditional F W L η (d n)
  let : IsFiniteMeasure V := terminal_finite F W L η (d n)
  let A := physicalTerminalWord F (d n) ⁻¹' negativeDegree (d n)
  let C := physicalTerminalTest F (d n) (exp J) ∩ physicalSmallTest F (d n) r
  let B := physicalInteriorTest F (d n) J
  have sub : C ⊆ A ∪ Bᶜ := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inl (physical_negative_all (even n) J ⟨hz,h⟩)
    exact Or.inr h
  change V.real A ≤ V.real C ∧ V.real C ≤ V.real A + ε
  exact ⟨measureReal_mono (negative_to_compact (even n) _ _),
    ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
      (add_le_add le_rfl (hn (even n)))⟩

#print axioms negative_limit_of_compacts
end KiwiLean.R033
