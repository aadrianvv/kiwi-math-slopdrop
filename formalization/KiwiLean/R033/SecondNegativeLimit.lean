import KiwiLean.R033.SecondNegativeAll
import KiwiLean.R033.SecondTerminalMixing

/-! Convergence of the conditional probability of a negative polynomial under the two softened tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem second_limit_of_compacts (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] {d : ℕ → ℕ} (big : Tendsto d atTop atTop)
    (even : ∀ n, Even (d n)) (μ L η : ℝ)
    (interior : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ J : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      Even n → (secondConditional F W L η n).real (secondInteriorTest F n μ J)ᶜ ≤ ε)
    (compact : ∀ {r K : ℝ}, 0 < r → r < 1 → 0 ≤ K → ∃ p : ℝ,
      Tendsto (fun n => (secondConditional F W L η (d n)).real
        (secondRightTest F (d n) μ K ∩ secondSmallTest F (d n) μ r)) atTop (𝓝 p)) :
    ∃ p : ℝ, Tendsto (fun n => (secondConditional F W L η (d n)).real
      (physicalDriftWord F (d n) μ ⁻¹' negativeDegree (d n))) atTop (𝓝 p) := by
  apply limit_by_outer_bounds
  intro ε ep
  obtain ⟨J,g⟩ := (interior ep).exists
  let r := exp (-1/(2*exp J))
  have r1 : r < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  obtain ⟨p,hp⟩ := compact (exp_pos _) r1 (exp_pos J).le
  refine ⟨_,p,hp,?_⟩
  filter_upwards [big.eventually g] with n hn
  let V := secondConditional F W L η (d n)
  let : IsFiniteMeasure V := second_finite F W L η (d n)
  let A := physicalDriftWord F (d n) μ ⁻¹' negativeDegree (d n)
  let C := secondRightTest F (d n) μ (exp J) ∩ secondSmallTest F (d n) μ r
  let B := secondInteriorTest F (d n) μ J
  have sub : C ⊆ A ∪ Bᶜ := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inl (second_negative_all (even n) μ J ⟨hz,h⟩)
    exact Or.inr h
  change V.real A ≤ V.real C ∧ V.real C ≤ V.real A + ε
  exact ⟨measureReal_mono (second_to_compact (even n) μ _ _),
    ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
      (add_le_add le_rfl (hn (even n)))⟩

theorem second_negative_limit (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 3 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    {μ L η : ℝ} (mp : 0 < μ) (lp : 0 ≤ L) (hp : 0 < η) :
    ∃ p : ℝ, Tendsto (fun n => (secondConditional F W L η (d n)).real
      (physicalDriftWord F (d n) μ ⁻¹' negativeDegree (d n))) atTop (𝓝 p) := by
  apply second_limit_of_compacts F W big even μ L η
    (fun {_} ep => second_interior_bound F ν H m0 m2 W raw ind noise good hg bp I mp lp hp ep)
  intro r K rp r1 kp
  let V := fun n => secondConditional F W L η (d n)
  let : ∀ n, IsFiniteMeasure (V n) := fun n => second_finite F W L η (d n)
  refine limit_by_fixed_tests V (fun n => secondRightTest F (d n) μ K)
    (fun n => secondSmallTest F (d n) μ r) ?_
  intro ε ep
  obtain ⟨m,S,_,ms,approx⟩ := second_disk_approx F ν μ m0 m2 W raw ind noise big lp η rp r1 ep
  obtain ⟨c,mix⟩ := second_terminal_mixing F ν H W raw ind noise good
    (lt_trans (by norm_num : (0:ℝ) < 3) hg) bp I big even d4 μ lp η kp (initial_prefix_mark F ms)
  exact ⟨_,c,mix,approx⟩

#print axioms second_negative_limit
end KiwiLean.R033
