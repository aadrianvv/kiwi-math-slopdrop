import KiwiLean.R404.TriangularShortcutMultiscaleProbability
import KiwiLean.R404.TriangularShortcutUniformCap
import KiwiLean.R404.TriangularShortcutMeshPower

/-! R404 SHORTCUTS §3: choose one scale in the manuscript order.
First select the disjoint-interval cap, then choose a tiny
shortcut radius to respect the displacement budget, and finally
pick the close-pair tolerance so the actual shortcut failure
power is small. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators Topology

namespace KiwiLean.R404.Triangular

/-- Raw finite-scale percolation estimates used by SHORTCUTS,
not high-probability path simplification assumptions. -/
structure ShortcutPublishedInputs (p : ℝ → Set.Icc (0 : ℝ) 1) (q C β : ℝ) : Prop where
  blocking : ∀ a > (0 : ℝ), ∀ᶠ R in atTop, ∀ c : Site,
    q ≤ (siteLaw (p R)).real (closedShortcutCircuit c (4*wideIntervalStep R a))
  bk : ∀ a > (0 : ℝ), ∀ᶠ R in atTop, ∀ c : Site,
    ShortcutOpenCrossingBK (p R) c (wideIntervalStep R a)
  six : ∀ δ η : ℝ, 0 < δ → 256*δ ≤ η → ∀ᶠ R in atTop, ∀ c : Site,
    (siteLaw (p R)).real {ω | AnnularShortcutSixArms ω c (2*shortcutGridCells R δ+1) (shortcutTestCells R η)} ≤
      C * (((2*shortcutGridCells R δ+1 : ℕ) : ℝ)/(shortcutTestCells R η : ℝ))^(2+β)

theorem exists_shortcutScale_under_budget (p : ℝ → Set.Icc (0 : ℝ) 1) {W γ a q C β ε b : ℝ}
    (hW : 0 < W) (hγ : 0 < γ) (ha : 0 < a) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC : 0 ≤ C) (hβ : 0 < β) (hε : 0 < ε) (hb : 0 < b)
    (raw : ShortcutPublishedInputs p q C β) :
    ∃ s : ShortcutScale, s.threshold = a ∧ s.delta ≤ γ ∧ s.cost ≤ b ∧
      ∀ᶠ R in atTop, (siteLaw (p R)).real (shortcutScaleFailure R W γ s) ≤ ε := by
  obtain ⟨n,hn⟩ := eventual_physicalWideInterval_count_cap (fun _ : Unit => p)
    hW ha hq hq₁ (half_pos hε) (fun _ => raw.blocking a ha) (fun _ => raw.bk a ha)
  let η := min (a/4) (min W (min γ (b/((n : ℝ)+1))))
  have hη : 0 < η := lt_min (by positivity) (lt_min hW (lt_min hγ (by positivity)))
  have hηa : η ≤ a/4 := min_le_left _ _
  have hηW : η ≤ W := (min_le_right _ _).trans (min_le_left _ _)
  have hηγ : η ≤ γ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηb : η ≤ b/((n : ℝ)+1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCost : (n : ℝ)*η ≤ b := by
    have H := (le_div_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mp hηb
    linarith only [H,hη]
  let A := 25*C*(3 : ℝ)^(2+β)*(96*W/η)^2*(96/η)^β
  have hc : Continuous (fun δ : ℝ => A*δ^β) := continuous_const.mul (Real.continuous_rpow_const hβ.le)
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) (ε/2) (half_pos hε)
  let δ := min (r/2) (η/256)
  have hδ : 0 < δ := lt_min (half_pos hr) (by positivity)
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδsmall : δ ≤ η/256 := min_le_right _ _
  have hErr : A*δ^β ≤ ε/2 := by
    have H := hr' (show dist δ 0 < r by simpa only [Real.dist_eq,sub_zero,abs_of_pos hδ] using hδr)
    simp only [Real.dist_eq,Real.zero_rpow hβ.ne',mul_zero,sub_zero] at H
    exact (le_abs_self _).trans H.le
  let s : ShortcutScale := ⟨δ,a,η,n,hδ,ha,hη.le,by linarith only [hηa,ha]⟩
  have hRδ : ∀ᶠ R : ℝ in atTop, 1 ≤ R*δ := by
    have ht : Tendsto (fun R : ℝ => δ*R) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hδ).mpr tendsto_id
    simpa only [mul_comm] using ht.eventually_ge_atTop (1 : ℝ)
  refine ⟨s,rfl,by linarith only [hδsmall,hηγ,hη],hCost,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),hRδ,hn (),raw.six δ η hδ (by linarith only [hδsmall])]
    with R hR hMesh hCount hSix
  have hLocal := measureReal_euclideanBadShortcut_delta_power (p R) hR hδ hMesh hδsmall hηW hηγ
    (show η ≤ 16*a by linarith only [hηa,ha]) hC hβ hSix
  exact (measureReal_union_le _ _).trans ((add_le_add (hLocal.trans hErr) hCount).trans (by ring_nf; exact le_rfl))

#print axioms exists_shortcutScale_under_budget

end KiwiLean.R404.Triangular
