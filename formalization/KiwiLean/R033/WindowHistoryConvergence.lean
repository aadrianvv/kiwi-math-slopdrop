import KiwiLean.R033.WindowHistoryInvariant
import KiwiLean.R033.ReverseWindowPosterior

/-! No lattice restriction remains on either endpoint. Histories
conditioned against convergent local walls have a single weak limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal MeasureTheory Topology

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s C M : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}

theorem WindowTilt.cluster (p : WindowTilt F P s l K g M)
    (cn : 0 ≤ C) (bound : WindowHeightBound F C) :
    ∃ (μ : ProbabilityMeasure ReverseHistory) (k : ℕ → ℕ),
      StrictMono k ∧ Tendsto (P ∘ k) atTop (𝓝 μ) := by
  obtain ⟨μ,_,k,mono,lim⟩ := (p.compact cn bound).isSeqCompact
    (fun n => subset_closure (Set.mem_range_self (f := P) n))
  exact ⟨μ,k,mono,lim⟩

theorem WindowTilt.tendsto (p : WindowTilt F P s l K g M)
    {Q : ℕ → ProbabilityMeasure ReverseHistory} (q : WindowTilt F Q s l K g M)
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Iic s, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    (cn : 0 ≤ C) (bound : WindowHeightBound F C)
    {μ : ProbabilityMeasure ReverseHistory} {k : ℕ → ℕ} (mono : StrictMono k)
    (u : Tendsto (P ∘ k) atTop (𝓝 μ)) : Tendsto Q atTop (𝓝 μ) := by
  have inv := q.invariant cn bound cf agree
  have i := p.invariant cn bound cf agree k mono μ u
  have sm := (p.comp mono).vanish bound u
  by_contra fail
  obtain ⟨S,hs,miss⟩ := not_tendsto_iff_exists_frequently_notMem.mp fail
  obtain ⟨r,inc,mr⟩ := extraction_of_frequently_atTop miss
  obtain ⟨ν,j,jm,v⟩ := (q.comp inc).cluster cn bound
  have iv := inv (r ∘ j) (inc.comp jm) ν v
  have q := q.comp (inc.comp jm)
  have sn := q.vanish bound v
  have eq : μ = ν := by
    apply unique_history_of_prices F (reverseProposals_standard F s) le_rfl cf fp sm sn _ i iv
    intro ε ep
    obtain ⟨J,D,jp,dp,lim⟩ := WindowTilt.good p.pos cn bound ep
    refine ⟨J,D,jp,dp,fun m => ⟨?_,?_⟩⟩
    · exact lim (p.comp mono) (fun d => mono.tendsto_atTop.eventually (agree d)) u m
    · exact lim q (fun d => (inc.comp jm).tendsto_atTop.eventually (agree d)) v m
  subst ν
  obtain ⟨n,hn⟩ := (v.eventually_mem hs).exists
  exact mr (j n) hn

theorem WindowHistories.convergence (obs : WindowHistories F P s l K g) {f : ℝ → ℝ}
    (cf : Continuous f) (fp : ∀ t ∈ Iic s, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r)) :
    ∃ μ, Tendsto P atTop (𝓝 μ) ∧ ReverseInvariant μ (reverseProposals F s) s f ∧
      (∀ᵐ z ∂(μ : Measure ReverseHistory), Tendsto z atTop (𝓝 0)) := by
  obtain ⟨B,cn,price⟩ := reverseWindow_posterior F
  have bound : WindowHeightBound F B := fun wide cover _ cg gp j _ => price wide cover cg gp j
  have p := obs.tilt (le_refl 1)
  obtain ⟨μ,k,mono,u⟩ := p.cluster cn bound
  exact ⟨μ,p.tendsto p cf fp agree cn bound mono u,
    p.invariant cn bound cf agree k mono μ u,(p.comp mono).vanish bound u⟩

#print axioms WindowTilt.tendsto
#print axioms WindowHistories.convergence
end KiwiLean.R033
