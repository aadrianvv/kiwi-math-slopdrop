import KiwiLean.R033.ReversePathTight
import KiwiLean.R033.SignedReverseLimit

/-! Any sequence of observations with expanding monitored windows
has a subsequential path limit. Its good-suffix bound is simultaneous
for all finite upper endpoints. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology

theorem reverse_path_cluster (F : FBM.{0} (1/2)) {s : ℝ} {f : ℝ → ℝ}
    (P : ℕ → ProbabilityMeasure C(ℝ,ℝ))
    (obs : ∀ w : ℝ, 0 ≤ w → ∀ᶠ n in atTop,
      Nonempty (ReverseObservation F (P n) s f (fun y t => y t) w)) :
    ∃ (μ : ProbabilityMeasure C(ℝ,ℝ)) (k : ℕ → ℕ), StrictMono k ∧ Tendsto (P ∘ k) atTop (𝓝 μ) := by
  let S := {Q : ProbabilityMeasure C(ℝ,ℝ) | ∃ (g : ℝ → ℝ) (w : ℝ),
    Nonempty (ReverseObservation F Q s g (fun y t => y t) w)}
  have compact : IsCompact (closure S) :=
    isCompact_closure_of_isTightMeasureSet (reverse_path_tight F s)
  obtain ⟨N,hn⟩ := eventually_atTop.mp (obs 0 le_rfl)
  let g := fun n => n+N
  have sm : StrictMono g := fun _ _ h => Nat.add_lt_add_right h _
  have incl (n : ℕ) : (P ∘ g) n ∈ closure S :=
    subset_closure (show P (g n) ∈ S from ⟨f,0,hn _ (Nat.le_add_left _ _)⟩)
  obtain ⟨μ,_,k,mono,lim⟩ := compact.isSeqCompact incl
  exact ⟨μ,g ∘ k,sm.comp mono,lim⟩

theorem reverse_path_good_cluster (F : FBM.{0} (1/2)) {ε : ℝ} (ep : 0 < ε) :
    ∃ J D : ℝ, 0 ≤ J ∧ 0 ≤ D ∧ ∀ (s : ℝ) (f : ℝ → ℝ) (P : ℕ → ProbabilityMeasure C(ℝ,ℝ)),
    (∀ w : ℝ, 0 ≤ w → ∀ᶠ n in atTop,
      Nonempty (ReverseObservation F (P n) s f (fun y t => y t) w)) →
    ∃ (μ : ProbabilityMeasure C(ℝ,ℝ)) (k : ℕ → ℕ),
      StrictMono k ∧ Tendsto (P ∘ k) atTop (𝓝 μ) ∧
      ∀ hi : ℝ, let G := {z : C(ℝ,ℝ) | goodReverseSuffix s hi J D (1/2) f z}
      MeasurableSet G ∧ (μ : Measure C(ℝ,ℝ)).real Gᶜ ≤ ε := by
  obtain ⟨J,D,jp,dp,lim⟩ := signed_reverse_limit F ep
  refine ⟨J,D,jp,dp,?_⟩
  intro s f P obs
  obtain ⟨μ,k,mono,weak⟩ := reverse_path_cluster F P obs
  refine ⟨μ,k,mono,weak,?_⟩
  intro hi
  exact lim weak s hi f (fun y t => y t) (fun _ => by fun_prop)
    (fun w h => mono.tendsto_atTop.eventually (obs w h))

#print axioms reverse_path_cluster
#print axioms reverse_path_good_cluster
end KiwiLean.R033
