import KiwiLean.R404.TriangularShortcutSegmentCount
import KiwiLean.R404.TriangularEuclideanShortcut

/-! R404 SHORTCUTS §3: the path-wide segment count at a fixed
physical scale. A simple path with many disjoint wide ordered
index intervals gives the actual disjoint-arm witnesses, not
just many entries in a deterministic grid. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

def manyPhysicalWideIntervals (R W a : ℝ) (n : ℕ) : Set Config :=
  {ω | ∃ (x y : Site) (p : latticeWalkGraph.Walk x y), p.IsPath ∧
    (∀ z ∈ p.support, z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W) ∧
    ∃ (L H : Fin n → ℕ), (∀ i, L i ≤ H i ∧ H i ≤ p.length ∧
      a ≤ dist (scaledEquilateral R (p.getVert (L i))) (scaledEquilateral R (p.getVert (H i)))) ∧
      Pairwise (fun i j => Disjoint (Icc (L i) (H i)) (Icc (L j) (H j)))}

theorem readsColors_manyPhysicalWideIntervals (R W a : ℝ) (n : ℕ) :
    ReadsColors (locatedDisk R 0 W) (manyPhysicalWideIntervals R W a n) := by
  intro ω ω' he
  suffices H : ∀ (ω₁ ω₂ : Config), EqOn ω₁ ω₂ (locatedDisk R 0 W) →
      ω₁ ∈ manyPhysicalWideIntervals R W a n → ω₂ ∈ manyPhysicalWideIntervals R W a n from
    ⟨H ω ω' he,H ω' ω he.symm⟩
  rintro ω₁ ω₂ h ⟨x,y,p,hPath,hSupport,w⟩
  refine ⟨x,y,p,hPath,fun z hz => ?_,w⟩
  have H := hSupport z hz
  have hz' : z ∈ locatedDisk R 0 W := by
    change dist (scaledEquilateral R z) 0 ≤ W
    simpa only [dist_zero_right] using H.2
  exact ⟨(h hz').symm.trans H.1,H.2⟩

theorem measurableSet_manyPhysicalWideIntervals {R : ℝ} (hR : 0 < R) (W a : ℝ) (n : ℕ) :
    MeasurableSet (manyPhysicalWideIntervals R W a n) :=
  (readsColors_manyPhysicalWideIntervals R W a n).measurableSet (finite_locatedDisk hR 0 W)

private theorem getVert_walk_on_indexRange {x y : Site} (p : latticeWalkGraph.Walk x y)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    Walk (p.getVert '' Icc i j) (p.getVert i) (p.getVert j) := by
  have h (k : ℕ) (hk : k ≤ j-i) : Walk (p.getVert '' Icc i j) (p.getVert i) (p.getVert (i+k)) := by
    induction k with
    | zero =>
      rw [add_zero]
      exact Walk.refl (show p.getVert i ∈ p.getVert '' Icc i j from ⟨i,⟨le_rfl,hij⟩,rfl⟩)
    | succ k ih =>
      have hw := ih (by omega)
      have ht : p.getVert (i+(k+1)) ∈ p.getVert '' Icc i j := ⟨_,⟨by omega,by omega⟩,rfl⟩
      exact hw.tail (by simpa only [add_assoc] using p.adj_getVert_succ (show i+k < p.length by omega)) ht
  simpa only [Nat.add_sub_of_le hij] using h (j-i) le_rfl

theorem manyPhysicalWideIntervals_subset_segments {R W a : ℝ} {B s n : ℕ}
    (hR : 0 < R) (hB : 2*(R*W) ≤ (B : ℝ)) (hs : 18*(s : ℝ) < R*a) :
    manyPhysicalWideIntervals R W a n ⊆ manyWideOpenSegments B s n := by
  rintro ω ⟨x,y,p,hPath,hSupport,L,H,hLH,hDis⟩
  refine ⟨⟨fun i => p.getVert '' Icc (L i) (H i),fun i => p.getVert (L i),fun i => p.getVert (H i),?_,
    ?_,?_,?_,fun i => getVert_walk_on_indexRange p (hLH i).1 (hLH i).2.1⟩⟩
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro u ⟨s,hs,rfl⟩ ⟨s',hs',he⟩
    have H' := hPath.getVert_injOn (hs'.2.trans (hLH j).2.1) (hs.2.trans (hLH i).2.1) he
    subst s'
    exact Set.disjoint_left.mp (hDis hij) hs hs'
  · rintro i _ ⟨k,_,rfl⟩
    exact (hSupport _ (p.getVert_mem_support k)).1
  · intro i
    change latticeDist 0 (p.getVert (L i)) ≤ B
    have h := (scaledEquilateral_latticeDist_comparison hR 0 (p.getVert (L i))).1
    have h0 : scaledEquilateral R 0 = 0 := by
      have h00 : equilateral 0 = 0 := norm_eq_zero.mp euclideanRadius_zero
      rw [scaledEquilateral,h00,smul_zero]
    rw [h0,dist_zero_left] at h
    exact_mod_cast h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hSupport _ (p.getVert_mem_support (L i))).2 hR.le) (by norm_num)).trans hB)
  · intro i
    have h := (scaledEquilateral_latticeDist_comparison hR (p.getVert (L i)) (p.getVert (H i))).2
    have hDist := mul_le_mul_of_nonneg_left (hLH i).2.2 hR.le
    have H' : (9 : ℝ)*(s : ℝ) < (latticeDist (p.getVert (L i)) (p.getVert (H i)) : ℝ) := by
      linarith only [h,hDist,hs]
    exact_mod_cast H'

theorem measureReal_manyPhysicalWideIntervals_le {R W a : ℝ} {B s n k : ℕ}
    (p : Set.Icc (0 : ℝ) 1) (hR : 0 < R) (hB : 2*(R*W) ≤ (B : ℝ))
    (hsa : 18*(s : ℝ) < R*a) (hs : 5 ≤ s) (hn : (2*(B/s+1)+1)^2*k ≤ n)
    {q : ℝ}
    (hC : ∀ j : boxAround 0 (B/s+1), q ≤ (siteLaw p).real (closedShortcutCircuit (shortcutGridCenter s j.val) (4*s)))
    (hBK : ∀ j : boxAround 0 (B/s+1), ShortcutOpenCrossingBK p (shortcutGridCenter s j.val) s) :
    (siteLaw p).real (manyPhysicalWideIntervals R W a n) ≤ (((2*(B/s+1)+1 : ℕ) : ℝ)^2)*(1-q)^k :=
  (measureReal_mono (manyPhysicalWideIntervals_subset_segments hR hB hsa)).trans
    (measureReal_manyWideOpenSegments_le p hs hn hC hBK)

#print axioms manyPhysicalWideIntervals_subset_segments
#print axioms measureReal_manyPhysicalWideIntervals_le

end KiwiLean.R404.Triangular
