import KiwiLean.R033.SuffixUniqueness

/-! A common component at arbitrarily late cuts descends to any earlier cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal MeasureTheory
variable {X : Type} [MeasurableSpace X]

def UniformPrefixPrice (P Q : Measure (ℕ → X))
    (γ : ∀ n : ℕ, Measure (Fin n → X))
    (A : ∀ n : ℕ, Set ((Fin n → X) × (ℕ → X))) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧
    ∃ G : Set (ℕ → X), MeasurableSet G ∧
    P.real (suffixAt m ⁻¹' Gᶜ) ≤ δ ∧ Q.real (suffixAt m ⁻¹' Gᶜ) ≤ δ ∧
    ∃ a : ℝ, 0 < a ∧ ∃ R : Measure (Fin m → X), IsProbabilityMeasure R ∧
    (∀ B : Set (Fin m → X), MeasurableSet B → ∀ y ∈ G,
      c * a * R.real B ≤ (γ m).real {u | (u,y) ∈ A m ∧ u ∈ B}) ∧
    ∀ y ∈ G, (γ m).real {u | (u,y) ∈ A m} ≤ a

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
theorem unique_from_suffix_prices (P Q : Measure (ℕ → X))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (γ : ∀ n : ℕ, Measure (Fin n → X)) [∀ n, IsProbabilityMeasure (γ n)]
    (A : ∀ n : ℕ, Set ((Fin n → X) × (ℕ → X))) (ma : ∀ n, MeasurableSet (A n))
    (u : ∀ n, prefixUpdateKernel (γ n) (A n) ∘ₘ P.map (initialSplit n) = P.map (initialSplit n))
    (v : ∀ n, prefixUpdateKernel (γ n) (A n) ∘ₘ Q.map (initialSplit n) = Q.map (initialSplit n))
    (price : UniformPrefixPrice P Q γ A) : P = Q := by
  let K := fun n => sequenceRefresh (initialSplit n) (γ n) (A n)
  let _ : ∀ n, IsMarkovKernel (K n) := fun n => sequenceRefresh_markov _ _ (ma n)
  apply halfline_resampling_uniqueness K P Q
    (fun n => (sequenceRefresh_invariant _ _ _ _).mpr (u n))
    (fun n => (sequenceRefresh_invariant _ _ _ _).mpr (v n))
  intro σ τ su tv s0 t0 sm tm
  let _ : IsFiniteMeasure σ := isFiniteMeasure_of_le P su
  let _ : IsFiniteMeasure τ := isFiniteMeasure_of_le Q tv
  let _ : NeZero σ := ⟨s0⟩
  let _ : NeZero τ := ⟨t0⟩
  let δ := min (σ.real univ) (τ.real univ) / 2
  have dp : 0 < δ := half_pos (lt_min measureReal_univ_pos measureReal_univ_pos)
  obtain ⟨c,cp,good⟩ := price δ dp
  refine ⟨inferInstance,inferInstance,c*δ,mul_pos cp dp,?_⟩
  intro n
  obtain ⟨m,h,G,mg,pl,ql,a,ap,R,rp,lo,hi⟩ := good n
  let f : (Fin m → X) → Fin n → X := fun z j => z (Fin.castLE h j)
  have mf : Measurable f := Measurable.of_eval fun j => measurable_pi_apply (Fin.castLE h j)
  refine ⟨R.map f,⟨by rw [Measure.map_apply mf MeasurableSet.univ,preimage_univ,measure_univ]⟩,?_⟩
  intro B mb
  have sl : 2*δ ≤ σ.real univ := by unfold δ; linarith only [min_le_left (σ.real univ) (τ.real univ)]
  have tl : 2*δ ≤ τ.real univ := by unfold δ; linarith only [min_le_right (σ.real univ) (τ.real univ)]
  rw [measureReal_def (R.map f),Measure.map_apply mf mb]
  exact ⟨suffix_minorant su m _ (ma m) (sm m) R mg sl pl ap cp lo hi _ (mf mb),
    suffix_minorant tv m _ (ma m) (tm m) R mg tl ql ap cp lo hi _ (mf mb)⟩

#print axioms unique_from_suffix_prices
end KiwiLean.R033
