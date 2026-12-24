import KiwiLean.R404.TriangularShortcutCompactLimit

/-! R404 SHORTCUTS §§3–4: combine the probabilistic simplification
event with deterministic actual equilateral compactness for any
sequence of configurations outside its small exceptional events. -/

noncomputable section

open Set Filter Function SimpleGraph
open scoped BoundedContinuousFunction Topology

namespace KiwiLean.R404.Triangular

def shortcutDyadicMarkScale (j : ℕ) : ℝ := (1/2 : ℝ)^j/16

theorem exists_equilateral_compact_good_events
    (p : ℝ → Set.Icc (0 : ℝ) 1) {W Wguard γ q C β ε : ℝ}
    (hW : 0 < W) (hWguard : W < Wguard) (hγ : 0 < γ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC : 0 ≤ C) (hβ : 0 < β) (hε : 0 < ε) (raw : ShortcutPublishedInputs p q C β) :
    ∃ (bad : ℝ → Set Config) (R₀ : ℝ) (J : ℝ → ℕ) (N : ℕ → ℕ), 0 < R₀ ∧
      (∀ R ≥ R₀, (siteLaw (p R)).real (bad R) ≤ ε) ∧ Tendsto J atTop atTop ∧
      ∀ (R : ℕ → ℝ) (ω : ℕ → Config) (x y : ℕ → Site),
        Tendsto R atTop atTop → (∀ m, R₀ ≤ R m) → (∀ m, ω m ∉ bad (R m)) →
        (∀ m, ∃ w : latticeWalkGraph.Walk (x m) (y m), w.IsPath ∧
          ∀ z ∈ w.support, z ∈ openSites (ω m) ∧ ‖scaledEquilateral (R m) z‖ ≤ W) →
        ∃ v : ∀ m, latticeWalkGraph.Walk (x m) (y m),
          (∀ m, (v m).IsPath ∧
            ∀ z ∈ (v m).support, z ∈ openSites (ω m) ∧ ‖scaledEquilateral (R m) z‖ ≤ Wguard) ∧
          Nonempty (EquilateralShortcutLimit R x y v (J ∘ R) shortcutDyadicMarkScale N Wguard γ) := by
  let a := shortcutDyadicMarkScale
  let e (j : ℕ) := ε/2/2^j
  have ha (j : ℕ) : 0 < a j := by dsimp [a,shortcutDyadicMarkScale]; positivity
  have he (j : ℕ) : 0 < e j := by dsimp [e]; positivity
  have hA : Tendsto a atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (1/2 : ℝ)^n/16) atTop (𝓝 0)
    simpa only [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)).div_const 16
  have hSum : HasSum e ε := hasSum_geometric_two' ε
  obtain ⟨s,J,hs,hJ,hDone⟩ := late_equilateral_paths_have_relaxed_shortcuts p hW hWguard hγ hq hq₁
    hC hβ raw a e ha he hSum.summable hSum.tsum_eq.le
  let bad (R : ℝ) := ⋃ j : Fin (J R), shortcutScaleFailure R Wguard γ (s j.val)
  obtain ⟨R₁,hR₁⟩ := eventually_atTop.1 hDone
  let R₀ := max R₁ 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBonus (R : ℝ) (h : R₀ ≤ R) := hR₁ R ((le_max_left _ _).trans h)
  refine ⟨bad,R₀,J,fun j => (s j).cap,hR₀,fun R h => (hBonus R h).1,hJ,?_⟩
  intro R ω x y hR hPos hGood hPath
  choose w hw hOpen using hPath
  have hV (m : ℕ) := (hBonus (R m) (hPos m)).2 (ω m) (hGood m) (x m) (y m) (w m) (hw m) (hOpen m)
  choose v hv hVOpen hClean using hV
  refine ⟨v,fun m => ⟨hv m,hVOpen m⟩,?_⟩
  refine exists_equilateral_shortcut_limit R x y v (J ∘ R) a (fun j => (s j).delta/2)
    (fun j => (s j).cap) (fun m => hR₀.trans_le (hPos m)) hR (hJ.comp hR) ha hA
    (fun j => half_pos (s j).delta_pos) hγ (fun m z hz => (hVOpen m z hz).2) ?_ hClean
  intro m j hj
  have hAvoid : ω m ∉ manyPhysicalWideIntervals (R m) Wguard (a j) (s j).cap := by
    intro hm
    apply hGood m
    apply mem_iUnion.mpr
    refine ⟨⟨j,hj⟩,Or.inr ?_⟩
    rwa [hs j]
  exact (euclideanPathPacking_lt_of_no_manyPhysicalWideIntervals (v m) (hv m) (hVOpen m) hAvoid).le

#print axioms exists_equilateral_compact_good_events

end KiwiLean.R404.Triangular
