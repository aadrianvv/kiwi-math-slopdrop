import KiwiLean.R404.ShortcutPolygonalCompactness

/-! R404 SHORTCUTS §4: mesh-rounding does not reintroduce shortcuts in
the uniform limit. Repeated interior values away from both original
endpoints are separated only by a constant-time interval. -/

noncomputable section

open Set Filter Function
open scoped BoundedContinuousFunction Topology

namespace KiwiLean.R404

def markedPathKnot {X : Type*} [PseudoMetricSpace X]
    (p : ℕ → X) (n J : ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ) (t : ShortcutTime) : ℕ :=
  pauseKnotIndex (shortcutPauseWeights p n J a N) (markedTravelTime n) n t.val

theorem markedPathKnot_le {X : Type*} [PseudoMetricSpace X]
    (p : ℕ → X) (n J : ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ) (t : ShortcutTime) :
    markedPathKnot p n J a N t ≤ n :=
  pauseKnotIndex_le _ _ _ _

theorem markedPathKnot_monotone {X : Type*} [PseudoMetricSpace X]
    (p : ℕ → X) (n J : ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ) :
    Monotone (markedPathKnot p n J a N) :=
  fun s _ h => pauseKnotIndex_mono s.property.1 h

theorem eventually_uniform_near_marked_knot
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → ℕ → X) (n J : ℕ → ℕ) (a mesh : ℕ → ℝ) (N : ℕ → ℕ)
    (hMesh₀ : ∀ m, 0 ≤ mesh m) (hMesh : Tendsto mesh atTop (𝓝 0))
    (hStep : ∀ m i, i < n m → dist (p m i) (p m (i+1)) ≤ mesh m)
    {g : ShortcutTime →ᵇ X}
    (hLim : Tendsto (fun m => markedBoundedPath (p m) (n m) (J m) a N) atTop (𝓝 g))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ m in atTop, ∀ t,
      dist (p m (markedPathKnot (p m) (n m) (J m) a N t)) (g t) < e := by
  have h₁ := Metric.tendsto_nhds.1 hLim (e/2) (by positivity)
  have h₂ : ∀ᶠ m in atTop, mesh m < e/2 := hMesh (Iio_mem_nhds (half_pos he))
  filter_upwards [h₁,h₂] with m hm₁ hm₂ t
  let f := markedBoundedPath (p m) (n m) (J m) a N
  let k := markedPathKnot (p m) (n m) (J m) a N t
  have hk : dist (p m k) (f t) ≤ mesh m := by
    rw [dist_comm]
    exact pausedPolygonalPath_distance_to_knot (p m) (shortcutPauseWeights_nonneg (p m) (n m) (J m) a N)
      (markedTravelTime_pos (n m)) t.property.1 (hMesh₀ m) (hStep m)
  have H := (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) t).trans_lt hm₁
  exact (dist_triangle (p m k) (f t) (g t)).trans_lt (by linarith only [hk,H,hm₂])

/-- Deterministic limit form of the multiscale shortcut argument.
The forbidden configurations are stated on ordered vertex indices,
so this theorem applies to literal graph paths without a topological
assumption on the discrete path. -/
theorem eq_on_interval_of_marked_limit_return
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → ℕ → X) (n J : ℕ → ℕ) (a δ mesh : ℕ → ℝ) (N : ℕ → ℕ) {γ : ℝ}
    (hγ : 0 < γ) (hA : Tendsto a atTop (𝓝 0)) (hδ : ∀ j, 0 < δ j)
    (hJ : Tendsto J atTop atTop)
    (hMesh₀ : ∀ m, 0 ≤ mesh m) (hMesh : Tendsto mesh atTop (𝓝 0))
    (hStep : ∀ m i, i < n m → dist (p m i) (p m (i+1)) ≤ mesh m)
    (hPack : ∀ m j, j < J m → shortcutPackingCount (p m) (n m+1) (a j) ≤ N j)
    (hClean : ∀ m j, j < J m → ∀ k l i, 0 < k → k < l → l < n m → k ≤ i → i ≤ l →
      dist (p m k) (p m l) ≤ δ j →
      γ ≤ dist (p m k) (p m 0) → γ ≤ dist (p m k) (p m (n m)) →
      dist (p m k) (p m i) ≤ 32*a j)
    {g : ShortcutTime →ᵇ X}
    (hLim : Tendsto (fun m => markedBoundedPath (p m) (n m) (J m) a N) atTop (𝓝 g))
    {s t : ShortcutTime} (hEq : g s = g t)
    (hFar₀ : γ < dist (g s) (g shortcutStart)) (hFar₁ : γ < dist (g s) (g shortcutEnd))
    {u : ShortcutTime} (hsu : s ≤ u) (hut : u ≤ t) :
    g u = g s := by
  by_contra hn
  let D := dist (g s) (g u)
  have hD : 0 < D := dist_pos.mpr (Ne.symm hn)
  have hSmall : ∀ᶠ j in atTop, a j < D/64 := hA (Iio_mem_nhds (by positivity))
  obtain ⟨j,hj⟩ := hSmall.exists
  let e := min (min (δ j/3) (γ/3))
    (min (D/8) (min ((dist (g s) (g shortcutStart)-γ)/3)
                       ((dist (g s) (g shortcutEnd)-γ)/5)))
  have he : 0 < e := by
    dsimp [e]
    exact lt_min (lt_min (div_pos (hδ j) (by norm_num)) (by positivity))
      (lt_min (by positivity) (lt_min (by linarith only [hFar₀]) (by linarith only [hFar₁])))
  have heδ : e ≤ δ j/3 := (min_le_left _ _).trans (min_le_left _ _)
  have heγ : e ≤ γ/3 := (min_le_left _ _).trans (min_le_right _ _)
  have heD : e ≤ D/8 := (min_le_right _ _).trans (min_le_left _ _)
  have he₀ : e ≤ (dist (g s) (g shortcutStart)-γ)/3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₁ : e ≤ (dist (g s) (g shortcutEnd)-γ)/5 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hFew : ∀ᶠ m in atTop, j < J m := (tendsto_atTop.1 hJ) (j+1)
  have hUnif := Metric.tendsto_nhds.1 hLim e he
  have hKnot := eventually_uniform_near_marked_knot p n J a mesh N hMesh₀ hMesh hStep hLim he
  obtain ⟨m,hmj,hmUnif,hmKnot⟩ := (hFew.and (hUnif.and hKnot)).exists
  let K := markedPathKnot (p m) (n m) (J m) a N
  let k := K s
  let l := K t
  let i := K u
  have hKI : k ≤ i := markedPathKnot_monotone (p m) (n m) (J m) a N hsu
  have hIL : i ≤ l := markedPathKnot_monotone (p m) (n m) (J m) a N hut
  have hkNear : dist (p m k) (g s) < e := hmKnot s
  have hlNear : dist (p m l) (g s) < e := by rw [hEq]; exact hmKnot t
  have hiNear : dist (p m i) (g u) < e := hmKnot u
  let F := markedBoundedPath (p m) (n m) (J m) a N
  have hStartNear : dist (p m 0) (g shortcutStart) < e := by
    rw [← markedBoundedPath_start (p m) (n m) (J m) a N]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := F) (g := g) shortcutStart).trans_lt hmUnif
  have hEndNear : dist (p m (n m)) (g shortcutEnd) < e := by
    rw [← markedBoundedPath_end (p m) (n m) (J m) a N (hPack m)]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := F) (g := g) shortcutEnd).trans_lt hmUnif
  have hNear : dist (p m k) (p m l) < 2*e := by
    have H := dist_triangle_right (p m k) (p m l) (g s)
    linarith only [H,hkNear,hlNear]
  have hFar (z : X) (v : X) (hz : dist v z < e) :
      dist (g s) z < dist (p m k) v+2*e := by
    have H := dist_triangle (g s) (p m k) z
    rw [dist_comm (g s) (p m k)] at H
    have K' := dist_triangle (p m k) v z
    linarith only [H,K',hkNear,hz]
  have h₀ : γ ≤ dist (p m k) (p m 0) := by
    linarith only [hFar _ _ hStartNear,he₀,he]
  have h₁ : γ ≤ dist (p m k) (p m (n m)) := by
    linarith only [hFar _ _ hEndNear,he₁,he]
  have hWide : 32*a j < dist (p m k) (p m i) := by
    change a j < D/64 at hj
    have H : D < dist (p m k) (p m i)+2*e := hFar _ _ hiNear
    linarith only [H,heD,hj,hD]
  have hk : 0 < k := by
    by_contra! h
    have h' : k = 0 := by omega
    rw [h',dist_self] at h₀
    exact hγ.not_ge h₀
  have hkl : k < l := by
    refine lt_of_le_of_ne (hKI.trans hIL) ?_
    intro H
    have H' : i = k := by omega
    have hPhysical : D < dist (p m k) (p m i)+2*e := hFar _ _ hiNear
    rw [H',dist_self] at hPhysical
    linarith only [hPhysical,heD,hD]
  have hl : l < n m := by
    have H := markedPathKnot_le (p m) (n m) (J m) a N t
    refine lt_of_le_of_ne H ?_
    intro H'
    rw [H'] at hNear
    linarith only [hNear,h₁,heγ,hγ]
  exact hWide.not_ge (hClean m j hmj k l i hk hkl hl hKI hIL (by
    linarith only [hNear,heδ,hδ j]) h₀ h₁)

#print axioms eventually_uniform_near_marked_knot
#print axioms eq_on_interval_of_marked_limit_return

end KiwiLean.R404
