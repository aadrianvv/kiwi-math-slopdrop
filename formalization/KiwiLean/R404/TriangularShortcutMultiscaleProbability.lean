import KiwiLean.R404.TriangularShortcutMultiscaleChain

/-! R404 SHORTCUTS §3: an explicit slowly growing number of scales
with simultaneous probability control. The finite prefix cut-off
is constructed rather than assumed. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators Topology

namespace KiwiLean.R404.Triangular

private lemma eventually_all_nat_lt {Y : Type*} {l : Filter Y} {P : ℕ → Y → Prop}
    (h : ∀ j, ∀ᶠ x in l, P j x) :
    ∀ n : ℕ, ∀ᶠ x in l, ∀ j < n, P j x := by
  intro n
  induction n with
  | zero => exact Eventually.of_forall (fun _ _ hj => (Nat.not_lt_zero _ hj).elim)
  | succ n ih =>
    filter_upwards [ih,h n] with x h₀ h₁ j hj
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hj) with h'|rfl
    · exact h₀ j h'
    · exact h₁

/-- Prefix budget for any eventual scale-wise tests. For each
fixed n, all n tests (and n ≤ floor R) eventually hold; taking the
maximal such prefix gives a deterministic J(R) tending to infinity. -/
theorem exists_growing_good_prefix {P : ℕ → ℝ → Prop}
    (h : ∀ j, ∀ᶠ R in atTop, P j R) :
    ∃ J : ℝ → ℕ, Tendsto J atTop atTop ∧ ∀ R, ∀ j < J R, P j R := by
  let J (R : ℝ) := Nat.findGreatest (fun n => ∀ j < n, P j R) ⌊R⌋₊
  have hJ (R : ℝ) : ∀ j < J R, P j R :=
    Nat.findGreatest_spec (P := fun n => ∀ j < n, P j R) (Nat.zero_le _)
      (by intro j hj; omega)
  refine ⟨J,tendsto_atTop.2 fun n => ?_,hJ⟩
  filter_upwards [eventually_all_nat_lt h n,eventually_ge_atTop (n : ℝ)] with R hN hR
  exact Nat.le_findGreatest (Nat.le_floor hR) hN

theorem exists_growing_prefix_with_summable_failure {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ → Measure Ω) [∀ R, IsFiniteMeasure (μ R)]
    (bad : ℕ → ℝ → Set Ω) (e : ℕ → ℝ) {ε : ℝ}
    (h₀ : ∀ j, 0 ≤ e j) (he : Summable e) (hSum : ∑' j, e j ≤ ε)
    (hCheck : ∀ j, ∀ᶠ R in atTop, (μ R).real (bad j R) ≤ e j)
    (P : ℕ → ℝ → Prop) (hOther : ∀ j, ∀ᶠ R in atTop, P j R) :
    ∃ J : ℝ → ℕ, Tendsto J atTop atTop ∧ (∀ R, ∀ j < J R, P j R) ∧
      ∀ R, (μ R).real (⋃ j : Fin (J R), bad j.val R) ≤ ε := by
  obtain ⟨J,hLim,hJ⟩ := exists_growing_good_prefix (fun j => (hCheck j).and (hOther j))
  refine ⟨J,hLim,fun R j hj => (hJ R j hj).2,?_⟩
  intro R
  calc
    _ ≤ ∑ j : Fin (J R), (μ R).real (bad j.val R) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ j : Fin (J R), e j.val := Finset.sum_le_sum (fun j _ => (hJ R j.val j.isLt).1)
    _ = ∑ j ∈ Finset.range (J R), e j := Fin.sum_univ_eq_sum_range e (J R)
    _ ≤ ∑' j, e j := he.sum_le_tsum _ (fun j _ => h₀ j)
    _ ≤ ε := hSum

def shortcutScaleFailure (R W γ : ℝ) (s : ShortcutScale) : Set Config :=
  euclideanBadShortcutEvent R W s.delta γ (16*s.threshold) s.radius ∪
    manyPhysicalWideIntervals R W s.threshold s.cap

/-- One high-probability event works for every input open simple
path in the fixed inner box. For every realization outside the measurable
failure envelope there is an actual length-J(R) multiscale chain. -/
theorem exists_late_multiscale_chain_outside_budget {p : ℝ → Set.Icc (0 : ℝ) 1}
    {W Wguard γ ε : ℝ} (s : ℕ → ShortcutScale) (e : ℕ → ℝ)
    (hBudget : ∀ n, W+shortcutBudget s n ≤ Wguard)
    (h₀ : ∀ j, 0 ≤ e j) (he : Summable e) (hSum : ∑' j, e j ≤ ε)
    (hCheck : ∀ j, ∀ᶠ R in atTop,
      (siteLaw (p R)).real (shortcutScaleFailure R Wguard γ (s j)) ≤ e j) :
    ∃ J : ℝ → ℕ, Tendsto J atTop atTop ∧
      ∀ᶠ R in atTop,
      (siteLaw (p R)).real (⋃ j : Fin (J R), shortcutScaleFailure R Wguard γ (s j.val)) ≤ ε ∧
      ∀ ω ∉ (⋃ j : Fin (J R), shortcutScaleFailure R Wguard γ (s j.val)),
        ∀ x y, ∀ w : latticeWalkGraph.Walk x y, w.IsPath →
          (∀ z ∈ w.support, z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W) →
          ∃ C : EquilateralShortcutChain ω R W γ s (J R) x y, C.path 0 = w := by
  have hm (j : ℕ) : ∀ᶠ R : ℝ in atTop, R⁻¹ ≤ (s j).threshold :=
    (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).eventually
      ((eventually_lt_nhds (s j).threshold_pos).mono fun _ h => h.le)
  obtain ⟨J,hLim,hMesh,hErr⟩ := exists_growing_prefix_with_summable_failure (fun R => siteLaw (p R))
    (fun j R => shortcutScaleFailure R Wguard γ (s j)) e h₀ he hSum hCheck _ hm
  refine ⟨J,hLim,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  refine ⟨hErr R,fun ω hω x y w hw hOpen => ?_⟩
  have hFail (j : ℕ) (hj : j < J R) : ω ∉ shortcutScaleFailure R Wguard γ (s j) :=
    fun h => hω (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)
  exact exists_equilateral_multiscale_chain hR s (J R) (hBudget _) (hMesh R)
    (fun j hj h => hFail j hj (Or.inl h))
    (fun j hj h => hFail j hj (Or.inr h)) w hw hOpen

#print axioms exists_growing_prefix_with_summable_failure
#print axioms exists_late_multiscale_chain_outside_budget

end KiwiLean.R404.Triangular
