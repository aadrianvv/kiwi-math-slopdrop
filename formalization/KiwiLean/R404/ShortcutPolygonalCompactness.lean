import KiwiLean.R404.ShortcutMarkedPolygonalPaths
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor

/-! R404 SHORTCUTS §4: mesh-independent compactness of the marked path
parametrizations. The bounded packing assumption concerns the literal
ordered intervals in the original paths, not their later polygonal times. -/

noncomputable section

open Set Filter Function
open scoped BoundedContinuousFunction Topology

namespace KiwiLean.R404

abbrev ShortcutTime := Set.Icc (0 : ℝ) 3

def shortcutStart : ShortcutTime := ⟨0, le_rfl, by norm_num⟩

def shortcutEnd : ShortcutTime := ⟨3, by norm_num, le_rfl⟩

def markedBoundedPath {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) (n J : ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ) : ShortcutTime →ᵇ X :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t => markedPolygonalPath p n J a N t.val,
      (continuous_pausedPolygonalPath p n _ _).comp continuous_subtype_val⟩

theorem markedBoundedPath_start {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) (n J : ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ) :
    markedBoundedPath p n J a N shortcutStart = p 0 :=
  pausedPolygonalPath_initial p n (shortcutPauseWeights_nonneg p n J a N) (markedTravelTime_pos n)

theorem markedBoundedPath_end {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) (n J : ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ)
    (hN : ∀ j < J, shortcutPackingCount p (n+1) (a j) ≤ N j) :
    markedBoundedPath p n J a N shortcutEnd = p n :=
  markedPolygonalPath_end p n J a N hN

theorem uniformEquicontinuous_markedBoundedPaths
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → ℕ → X) (n J : ℕ → ℕ) (a mesh : ℕ → ℝ) (N : ℕ → ℕ)
    (ha : ∀ j, 0 < a j) (hA : Tendsto a atTop (𝓝 0)) (hJ : Tendsto J atTop atTop)
    (hMesh : Tendsto mesh atTop (𝓝 0))
    (hStep : ∀ m i, i < n m → dist (p m i) (p m (i+1)) ≤ mesh m) :
    UniformEquicontinuous (fun (m : ℕ) (t : ShortcutTime) => markedBoundedPath (p m) (n m) (J m) a N t) := by
  let F (m : ℕ) := markedBoundedPath (p m) (n m) (J m) a N
  change UniformEquicontinuous (fun m t => F m t)
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  have hSmall : ∀ᶠ j in atTop, a j < ε/5 := hA (Iio_mem_nhds (by positivity))
  obtain ⟨j,hj'⟩ := hSmall.exists
  have hTail' : ∀ᶠ m in atTop, j < J m ∧ mesh m < a j := by
    filter_upwards [(tendsto_atTop.1 hJ) (j+1),hMesh (Iio_mem_nhds (ha j))] with m h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 hTail'
  have hEarly : UniformEquicontinuous (fun (m : Fin M) (t : ShortcutTime) => F m.val t) :=
    uniformEquicontinuous_finite.2 (fun m => CompactSpace.uniformContinuous_of_continuous (F m.val).continuous)
  obtain ⟨d,hd,hEd⟩ := Metric.uniformEquicontinuous_iff.1 hEarly ε hε
  let e := (1/2 : ℝ)^j/(2*(N j : ℝ)+2)
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨min d e, lt_min hd he, fun s t hst m => ?_⟩
  by_cases hm : m < M
  · exact hEd s t (hst.trans_le (min_le_left _ _)) ⟨m,hm⟩
  · obtain ⟨hJm,hmm⟩ := hM m (le_of_not_gt hm)
    have hST : |s.val-t.val| < e := by
      have hh := hst.trans_le (min_le_right d e)
      change dist s.val t.val < e at hh
      rwa [Real.dist_eq] at hh
    exact (markedPolygonalPath_modulus (p m) (n m) (J m) a N hJm (ha j)
      (fun i hi => (hStep m i hi).trans hmm.le) s.property.1 t.property.1 hST).trans_lt
      (by linarith only [hj'])

/-- Actual uniform subsequential convergence of equicontinuous marked
polygonal paths on the fixed time interval `[0, 3]`. -/
theorem exists_marked_boundPath_uniform_subseq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    (p : ℕ → ℕ → X) (n J : ℕ → ℕ) (a mesh : ℕ → ℝ) (N : ℕ → ℕ) (B : ℝ)
    (ha : ∀ j, 0 < a j) (hA : Tendsto a atTop (𝓝 0)) (hJ : Tendsto J atTop atTop)
    (hMesh : Tendsto mesh atTop (𝓝 0))
    (hStep : ∀ m i, i < n m → dist (p m i) (p m (i+1)) ≤ mesh m)
    (hB : ∀ m i, i ≤ n m → ‖p m i‖ ≤ B) :
    ∃ (g : ShortcutTime →ᵇ X) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ t, ‖g t‖ ≤ B) ∧
      Tendsto (fun m => markedBoundedPath (p (φ m)) (n (φ m)) (J (φ m)) a N) atTop (𝓝 g) := by
  let F (m : ℕ) := markedBoundedPath (p m) (n m) (J m) a N
  let S : Set X := Metric.closedBall 0 B
  have hS : ∀ (f : ShortcutTime →ᵇ X) (t : ShortcutTime), f ∈ range F → f t ∈ S := by
    rintro f t ⟨m,rfl⟩
    change dist (F m t) 0 ≤ B
    rw [dist_zero_right]
    exact pausedPolygonalPath_norm_le (p m) (shortcutPauseWeights_nonneg (p m) (n m) (J m) a N)
      (markedTravelTime_pos (n m)) t.property.1 (hB m)
  have hEqu : Equicontinuous (fun (f : range F) (t : ShortcutTime) => f.val t) := by
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨d,hd,hD⟩ := Metric.uniformEquicontinuous_iff.1
      (uniformEquicontinuous_markedBoundedPaths p n J a mesh N ha hA hJ hMesh hStep) ε hε
    refine ⟨d,hd,fun s t hst f => ?_⟩
    obtain ⟨m,hm⟩ := f.property
    rw [← hm]
    exact hD s t hst m
  have hc := BoundedContinuousFunction.arzela_ascoli S (isCompact_closedBall _ _) (range F) hS hEqu
  obtain ⟨g,hg,φ,hφ,hLim⟩ := hc.tendsto_subseq (fun m => subset_closure (mem_range_self m))
  refine ⟨g,φ,hφ,fun t => ?_,hLim⟩
  have hClosed : IsClosed {f : ShortcutTime →ᵇ X | f t ∈ S} :=
    Metric.isClosed_closedBall.preimage (BoundedContinuousFunction.lipschitz_eval_const t).continuous
  have hgS := (closure_minimal (fun f hf => hS f t hf) hClosed) hg
  change dist (g t) 0 ≤ B at hgS
  rwa [dist_zero_right] at hgS

#print axioms uniformEquicontinuous_markedBoundedPaths
#print axioms exists_marked_boundPath_uniform_subseq

end KiwiLean.R404
