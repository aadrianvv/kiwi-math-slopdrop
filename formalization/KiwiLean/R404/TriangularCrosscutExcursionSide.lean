import KiwiLean.R404.TriangularCrosscutLowerEdges

/-! R404: once a consecutive excursion misses the crossing except
possibly at its two ends, a single strict-lower point puts its
entire polygonal trace on the closed lower side. This propagates
through genuine adjacent triangle edges, with no cluster premises. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular.RectangleCrossing

variable {s : ℕ} (r : RectangleCrossing s)

theorem sitePoint_mem_band_of_mem_rectangle {x : Site} (hx : x ∈ attachmentRectangle s) :
    sitePoint x ∈ exteriorBand s := by
  obtain ⟨hl,hr⟩ := hx.1
  change (s : ℝ) ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ 2*(s : ℝ)
  exact_mod_cast And.intro hl hr

theorem sitePoint_left_mem_edgeImage (a b : Site) : sitePoint a ∈ edgeImage a b :=
  ⟨0,by norm_num,(edgePoint_zero a b).symm⟩

theorem sitePoint_right_mem_edgeImage (a b : Site) : sitePoint b ∈ edgeImage a b :=
  ⟨1,by norm_num,(edgePoint_one a b).symm⟩

theorem graphWalkTrace_subset_lower_of_excursion {U : Set Site} (hU : U ⊆ attachmentRectangle s)
    {a b : U} (p : (siteInducedGraph U).Walk a b)
    (hInterior : ∀ i, 0 < i → i < p.length → (p.getVert i).val ∉ r.vertices)
    {z : Plane} (hz : z ∈ graphWalkTrace p) (hzT : z ∉ r.trace) (hzU : z ∉ r.upperPlane) :
    graphWalkTrace p ⊆ r.upperPlaneᶜ := by
  let v (k : ℕ) := (p.getVert k).val
  let P (k : ℕ) := sitePoint (v k) ∉ r.upperPlane
  have hB (k : ℕ) : sitePoint (v k) ∈ exteriorBand s :=
    sitePoint_mem_band_of_mem_rectangle (hU (p.getVert k).property)
  have hT (k : ℕ) (hk₀ : 0 < k) (hkL : k < p.length) : sitePoint (v k) ∉ r.trace :=
    fun ht => hInterior k hk₀ hkL ((r.sitePoint_mem_trace_iff_vertices (v k)).mp ht)
  rw [graphWalkTrace_indexed] at hz
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  have hkL : k.val < p.length := k.isLt
  have hKEdge : edgeImage (v k.val) (v (k.val+1)) ⊆ r.upperPlaneᶜ :=
    r.edgeImage_subset_lower_of_strictLower_point (p.adj_getVert_succ hkL)
      (hB k.val) (hB (k.val+1)) hk hzT hzU
  by_cases hlen : p.length ≤ 1
  · intro y hy
    rw [graphWalkTrace_indexed] at hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    have hi' : i.val < p.length := i.isLt
    have he : i.val = k.val := by omega
    rw [← he] at hKEdge
    exact hKEdge hi
  · have hSeed : ∃ i, 0 < i ∧ i < p.length ∧ P i := by
      by_cases hK0 : k.val = 0
      · exact ⟨k.val+1,by omega,by omega,
          hKEdge (sitePoint_right_mem_edgeImage (v k.val) (v (k.val+1)))⟩
      · exact ⟨k.val,by omega,hkL,
          hKEdge (sitePoint_left_mem_edgeImage (v k.val) (v (k.val+1)))⟩
    have hStep (i : ℕ) (hi₀ : 0 < i) (hiL : i+1 < p.length) : P i ↔ P (i+1) := by
      have ha : adjacent (v i) (v (i+1)) := p.adj_getVert_succ (by omega)
      have hA := sitePoint_left_mem_edgeImage (v i) (v (i+1))
      have hB' := sitePoint_right_mem_edgeImage (v i) (v (i+1))
      exact ⟨fun h => (r.edgeImage_subset_lower_of_strictLower_point ha
        (hB i) (hB (i+1)) hA (hT i hi₀ (by omega)) h) hB',
        fun h => (r.edgeImage_subset_lower_of_strictLower_point ha
          (hB i) (hB (i+1)) hB' (hT (i+1) (by omega) hiL) h) hA⟩
    have hInterval {i j : ℕ} (hi₀ : 0 < i) (hij : i ≤ j) (hjL : j < p.length) :
        P i ↔ P j := by
      revert hjL
      refine Nat.le_induction (fun _ => Iff.rfl) (fun m hm ih h => ?_) j hij
      exact (ih (by omega)).trans (hStep m (by omega) h)
    obtain ⟨i,hi₀,hiL,hiP⟩ := hSeed
    have hAll (j : ℕ) (hj₀ : 0 < j) (hjL : j < p.length) : P j := by
      rcases le_total i j with h | h
      · exact (hInterval hi₀ h hjL).mp hiP
      · exact (hInterval hj₀ h hiL).mpr hiP
    intro w hw
    rw [graphWalkTrace_indexed] at hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    have hjL : j.val < p.length := j.isLt
    by_cases hj₀ : 0 < j.val
    · exact (r.edgeImage_subset_lower_of_strictLower_point (p.adj_getVert_succ hjL)
        (hB j.val) (hB (j.val+1)) (sitePoint_left_mem_edgeImage _ _)
        (hT _ hj₀ hjL) (hAll _ hj₀ hjL)) hj
    · have hL : j.val+1 < p.length := by omega
      exact (r.edgeImage_subset_lower_of_strictLower_point (p.adj_getVert_succ hjL)
        (hB j.val) (hB (j.val+1)) (sitePoint_right_mem_edgeImage _ _)
        (hT _ (by omega) hL) (hAll _ (by omega) hL)) hj

#print axioms graphWalkTrace_subset_lower_of_excursion

end KiwiLean.R404.Triangular.RectangleCrossing
