import KiwiLean.R033.ReverseHistoryUnique

/-! Compactness and common-prefix uniqueness give convergence along the
whole sequence. The same limit works for any other sequence with the
same clock, wall and Gaussian prefix laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def ReverseLimitInvariant (P : ℕ → ProbabilityMeasure ReverseHistory)
    (γ : ∀ m, Measure (ReverseHead m)) (hi : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ → ℕ), StrictMono k → ∀ μ, Tendsto (P ∘ k) atTop (𝓝 μ) → ReverseInvariant μ γ hi f

theorem reverse_history_tendsto {F : FBM.{0} (1/2)}
    {γ : ∀ m, Measure (ReverseHead m)} [∀ m, IsProbabilityMeasure (γ m)]
    {s hi : ℝ} {f : ℝ → ℝ} (std : StandardReversePrefix γ s hi) (le : s ≤ hi)
    (cf : Continuous f) (fp : ∀ t ∈ Iic hi, 0 ≤ f t)
    {P Q : ℕ → ProbabilityMeasure ReverseHistory} {μ : ProbabilityMeasure ReverseHistory}
    (p : ExpandingReverseWindows F P s f) (q : ExpandingReverseWindows F Q s f)
    (u : Tendsto P atTop (𝓝 μ)) (i : ReverseInvariant μ γ hi f)
    (inv : ReverseLimitInvariant Q γ hi f) : Tendsto Q atTop (𝓝 μ) := by
  by_contra fail
  obtain ⟨S,hs,miss⟩ := not_tendsto_iff_exists_frequently_notMem.mp fail
  obtain ⟨k,mono,hk⟩ := extraction_of_frequently_atTop miss
  obtain ⟨ν,l,inc,v⟩ := reverse_history_cluster (q.comp mono)
  have ij := inv (k ∘ l) (mono.comp inc) ν v
  have eq := unique_reverse_history_limits std le cf fp p ((q.comp mono).comp inc) u v i ij
  subst ν
  obtain ⟨n,hn⟩ := (v.eventually_mem hs).exists
  exact hk (l n) hn

theorem reverse_history_converges {F : FBM.{0} (1/2)}
    {γ : ∀ m, Measure (ReverseHead m)} [∀ m, IsProbabilityMeasure (γ m)]
    {s hi : ℝ} {f : ℝ → ℝ} (std : StandardReversePrefix γ s hi) (le : s ≤ hi)
    (cf : Continuous f) (fp : ∀ t ∈ Iic hi, 0 ≤ f t)
    {P : ℕ → ProbabilityMeasure ReverseHistory}
    (obs : ExpandingReverseWindows F P s f) (inv : ReverseLimitInvariant P γ hi f) :
    ∃ μ, Tendsto P atTop (𝓝 μ) ∧ ReverseInvariant μ γ hi f ∧
      (∀ᵐ z ∂(μ : Measure ReverseHistory), Tendsto z atTop (𝓝 0)) ∧
      Tendsto (fun n => (P n).map reverseRows) atTop (𝓝 (μ.map reverseRows)) := by
  obtain ⟨μ,k,mono,u⟩ := reverse_history_cluster obs
  have i := inv k mono μ u
  have lim := reverse_history_tendsto std le cf fp (obs.comp mono) obs u i inv
  exact ⟨μ,lim,i,reverse_history_small_ae obs lim,
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ lim reverseRows_continuous⟩

#print axioms reverse_history_tendsto
#print axioms reverse_history_converges
end KiwiLean.R033
