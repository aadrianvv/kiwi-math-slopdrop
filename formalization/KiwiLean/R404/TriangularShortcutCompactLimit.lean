import KiwiLean.R404.ShortcutPolygonalNoLoop
import KiwiLean.R404.TriangularShortcutScaleLadder
import Mathlib.Analysis.SpecificLimits.Basic

/-! R404 SHORTCUTS §4: specialize the compactness and no-return proofs to
actual triangular graph paths, with the mesh bound derived from literal
equilateral nearest-neighbor steps. -/

noncomputable section

open Set Filter Function SimpleGraph
open scoped BoundedContinuousFunction Topology

namespace KiwiLean.R404.Triangular

def equilateralPathVertices {x y : Site} (R : ℝ) (w : latticeWalkGraph.Walk x y)
    (i : ℕ) : PhysicalPlane :=
  scaledEquilateral R (w.getVert i)

theorem euclideanPathPacking_eq_vertex_packing {x y : Site} (R a : ℝ)
    (w : latticeWalkGraph.Walk x y) :
    euclideanPathPacking R a w = shortcutPackingCount (equilateralPathVertices R w) (w.length+1) a := by
  let L := w.support.map (scaledEquilateral R)
  have hL : L.length = w.length+1 := by rw [List.length_map,w.length_support]
  have hp (i : ℕ) (hi : i < w.length+1) :
      shortcutListPoint L i = equilateralPathVertices R w i :=
    w.shortcutListPoint_map_support _ (Nat.lt_succ_iff.mp hi)
  change shortcutPackingCount (shortcutListPoint L) L.length a = _
  rw [hL]
  apply le_antisymm
  · exact shortcutPackingCount_mono_of_ordered_subsequence id (fun _ h => h) (fun _ _ h _ => h) hp
  · exact shortcutPackingCount_mono_of_ordered_subsequence id (fun _ h => h) (fun _ _ h _ => h)
      (fun i hi => (hp i hi).symm)

theorem equilateralPathVertices_step {x y : Site} {R : ℝ} (hR : 0 < R)
    (w : latticeWalkGraph.Walk x y) {i : ℕ} (hi : i < w.length) :
    dist (equilateralPathVertices R w i) (equilateralPathVertices R w (i+1)) = R⁻¹ := by
  have H : adjacent (w.getVert i) (w.getVert (i+1)) := w.adj_getVert_succ hi
  unfold equilateralPathVertices
  rw [dist_comm,dist_scaledEquilateral_eq hR,euclideanRadius_sub_of_adjacent H,one_div]

structure EquilateralShortcutLimit
    (R : ℕ → ℝ) (x y : ℕ → Site) (w : ∀ m, latticeWalkGraph.Walk (x m) (y m))
    (J : ℕ → ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ) (B γ : ℝ) where
  limit : ShortcutTime →ᵇ PhysicalPlane
  subsequence : ℕ → ℕ
  strict : StrictMono subsequence
  bound : ∀ t, ‖limit t‖ ≤ B
  uniform : Tendsto (fun m =>
    let k := subsequence m
    markedBoundedPath (equilateralPathVertices (R k) (w k)) (w k).length (J k) a N) atTop (𝓝 limit)
  initial : Tendsto (fun m => scaledEquilateral (R (subsequence m)) (x (subsequence m)))
    atTop (𝓝 (limit shortcutStart))
  terminal : Tendsto (fun m => scaledEquilateral (R (subsequence m)) (y (subsequence m)))
    atTop (𝓝 (limit shortcutEnd))
  constant_return : ∀ {s t u : ShortcutTime}, limit s = limit t →
    2*γ < dist (limit s) (limit shortcutStart) → 2*γ < dist (limit s) (limit shortcutEnd) →
    s ≤ u → u ≤ t → limit u = limit s

theorem exists_equilateral_shortcut_limit
    (R : ℕ → ℝ) (x y : ℕ → Site) (w : ∀ m, latticeWalkGraph.Walk (x m) (y m))
    (J : ℕ → ℕ) (a δ : ℕ → ℝ) (N : ℕ → ℕ) {B γ : ℝ}
    (hR₀ : ∀ m, 0 < R m) (hR : Tendsto R atTop atTop)
    (hJ : Tendsto J atTop atTop) (ha : ∀ j, 0 < a j) (hA : Tendsto a atTop (𝓝 0))
    (hδ : ∀ j, 0 < δ j) (hγ : 0 < γ)
    (hBound : ∀ m z, z ∈ (w m).support → ‖scaledEquilateral (R m) z‖ ≤ B)
    (hPack : ∀ m j, j < J m → euclideanPathPacking (R m) (a j) (w m) ≤ N j)
    (hNo : ∀ m j, j < J m → ¬EquilateralShortcutViolation (R m) (δ j) (2*γ) (2*a j) (w m)) :
    Nonempty (EquilateralShortcutLimit R x y w J a N B γ) := by
  let p (m : ℕ) := equilateralPathVertices (R m) (w m)
  let n (m : ℕ) := (w m).length
  let mesh (m : ℕ) := (R m)⁻¹
  have hMesh : Tendsto mesh atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have hMesh₀ (m : ℕ) : 0 ≤ mesh m := inv_nonneg.mpr (hR₀ m).le
  have hStep (m i : ℕ) (hi : i < n m) : dist (p m i) (p m (i+1)) ≤ mesh m :=
    (equilateralPathVertices_step (hR₀ m) (w m) hi).le
  have hN (m j : ℕ) (hj : j < J m) : shortcutPackingCount (p m) (n m+1) (a j) ≤ N j := by
    rw [← euclideanPathPacking_eq_vertex_packing]
    exact hPack m j hj
  obtain ⟨g,φ,hφ,hB,hLim⟩ := exists_marked_boundPath_uniform_subseq p n J a mesh N B ha hA hJ
    hMesh hStep (fun m i _ => hBound m _ ((w m).getVert_mem_support i))
  refine ⟨⟨g,φ,hφ,hB,hLim,?_,?_,?_⟩⟩
  · have H := ((BoundedContinuousFunction.lipschitz_eval_const (β := PhysicalPlane) shortcutStart).continuous.tendsto g).comp hLim
    simpa only [Function.comp_def,markedBoundedPath_start,p,equilateralPathVertices,SimpleGraph.Walk.getVert_zero] using H
  · have H := ((BoundedContinuousFunction.lipschitz_eval_const (β := PhysicalPlane) shortcutEnd).continuous.tendsto g).comp hLim
    have hEnd (m : ℕ) : markedBoundedPath (p m) (n m) (J m) a N shortcutEnd =
        scaledEquilateral (R m) (y m) := by
      rw [markedBoundedPath_end (p m) (n m) (J m) a N (hN m)]
      simp [p,n,equilateralPathVertices]
    simpa only [Function.comp_def,hEnd] using H
  · intro s t u hEq hFirst hLast hsu hut
    refine eq_on_interval_of_marked_limit_return (p ∘ φ) (n ∘ φ) (J ∘ φ) a δ (mesh ∘ φ) N
      (show 0 < 2*γ by positivity) hA hδ (hJ.comp hφ.tendsto_atTop)
      (fun m => hMesh₀ _) (hMesh.comp hφ.tendsto_atTop) (fun m => hStep (φ m))
      (fun m => hN (φ m)) ?_ hLim hEq hFirst hLast hsu hut
    intro m j hj k l i hk hkl hl hki hil hNear hFirst' hLast'
    by_contra! hWide
    apply hNo (φ m) j hj
    refine ⟨k,l,k,i,hk,hkl,hl,le_rfl,hkl.le,hki,hil,hNear,hFirst',hLast',?_⟩
    change 16*(2*a j) < dist ((p ∘ φ) m k) ((p ∘ φ) m i)
    linarith only [hWide]

#print axioms euclideanPathPacking_eq_vertex_packing
#print axioms exists_equilateral_shortcut_limit

end KiwiLean.R404.Triangular
