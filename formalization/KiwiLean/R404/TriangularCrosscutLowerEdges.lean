import KiwiLean.R404.TriangularCrosscutGraphWalk

/-! R404: the open part of a triangular edge not used by a crosscut
does not meet that crosscut, even at a transverse geometric point.
A witness below the crosscut propagates along the whole unused
edge, including its non-contact endpoints. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular.RectangleCrossing

variable {s : ℕ} (r : RectangleCrossing s)

theorem sitePoint_mem_trace_iff_vertices (x : Site) : sitePoint x ∈ r.trace ↔ x ∈ r.vertices := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨a,d,ha,hae⟩ := adjacent_unit_image (r.edge i)
    rw [hae] at hi
    obtain ⟨q,hq,h⟩ := hi
    rw [edgePoint_unit] at h
    have hp := congrArg (parallelCoord d) h.symm
    rw [parallelCoord_unitPoint,parallelCoord_sitePoint] at hp
    obtain ⟨z,hz,hz'⟩ := unitPoint_endpoints a d (unit_parameter_of_integer hq hp)
    have hzx : z = x := sitePoint_injective (hz'.symm.trans h.symm)
    rw [hzx,← ha] at hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with h | h
    · exact ⟨i.castSucc,h.symm⟩
    · exact ⟨i.succ,h.symm⟩
  · exact pathVertex_mem_finitePathTrace (Nat.succ_pos _) r.path

theorem edgeImage_inter_trace_subset_endpoints {a b : Site} (hab : adjacent a b)
    (hn : ¬ edgeImage a b ⊆ r.trace) :
    edgeImage a b ∩ r.trace ⊆ {sitePoint a,sitePoint b} := by
  rintro z ⟨hz,ht⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  obtain ⟨x,hxa,hxr⟩ := adjacent_edge_images_nonempty_implies_common_site hab (r.edge i) ⟨z,hz,hi⟩
  obtain ⟨y,_,_,hy,he⟩ := edgeImage_with_common_source hab hxa
  obtain ⟨w,_,_,hw,he'⟩ := edgeImage_with_common_source (r.edge i) hxr
  have hne : y ≠ w := by
    intro hn'
    apply hn
    rw [he,hn',← he']
    exact subset_iUnion (fun j => edgeImage (r.path j.castSucc) (r.path j.succ)) i
  have hq : z = sitePoint x :=
    edgeImage_common_source_inter_subset hy hw hne ⟨he ▸ hz,he' ▸ hi⟩
  rw [hq]
  simp only [mem_insert_iff,mem_singleton_iff] at hxa ⊢
  exact hxa.imp (congrArg sitePoint) (congrArg sitePoint)

theorem edgeImage_subset_band {a b : Site} (ha : sitePoint a ∈ exteriorBand s)
    (hb : sitePoint b ∈ exteriorBand s) : edgeImage a b ⊆ exteriorBand s := by
  rintro x ⟨q,hq,rfl⟩
  have hp := convex_exteriorBand s ha hb (sub_nonneg.mpr hq.2) hq.1 (sub_add_cancel _ _)
  have he : edgePoint a b q = (1-q) • sitePoint a + q • sitePoint b := by
    apply Prod.ext <;> simp only [edgePoint,sitePoint,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  exact he.symm ▸ hp

/-- Two points in an unused edge that each miss the crossing trace
are joined within that edge by a line off the trace. -/
theorem joinedIn_offTrace_of_edgeImage {a b : Site} (hab : adjacent a b)
    (ha : sitePoint a ∈ exteriorBand s) (hb : sitePoint b ∈ exteriorBand s)
    {x y : Plane} (hx : x ∈ edgeImage a b) (hy : y ∈ edgeImage a b)
    (hxT : x ∉ r.trace) (hyT : y ∉ r.trace) :
    JoinedIn (exteriorBand s ∩ r.traceᶜ) x y := by
  have hn : ¬ edgeImage a b ⊆ r.trace := fun h => hxT (h hx)
  obtain ⟨t,ht,htx⟩ := hx
  obtain ⟨u,hu,huy⟩ := hy
  let f (z : ℝ) := edgePoint a b ((1-z)*t+z*u)
  have hf : Continuous f := by unfold f edgePoint; fun_prop
  apply JoinedIn.ofLine hf.continuousOn
  · simpa only [f,sub_zero,one_mul,zero_mul,add_zero] using htx.symm
  · simpa only [f,sub_self,zero_mul,one_mul,zero_add] using huy.symm
  · rintro w ⟨z,hz,rfl⟩
    let v := (1-z)*t+z*u
    have hz' : v ∈ Icc (min t u) (max t u) :=
      convex_Icc _ _ ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
        (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel _ _)
    have hv : v ∈ Icc (0 : ℝ) 1 :=
      ⟨(le_min ht.1 hu.1).trans hz'.1,hz'.2.trans (max_le ht.2 hu.2)⟩
    have he : f z ∈ edgeImage a b := ⟨v,hv,rfl⟩
    refine ⟨edgeImage_subset_band ha hb he,?_⟩
    intro hT
    have hh := r.edgeImage_inter_trace_subset_endpoints hab hn ⟨he,hT⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hh
    rcases hh with hh | hh
    · have hzero : v = 0 := edgePoint_injective (adjacent_ne hab) (hh.trans (edgePoint_zero a b).symm)
      have ht' : t = 0 ∨ u = 0 := by
        by_contra! h
        have hmin : 0 < min t u := lt_min (lt_of_le_of_ne ht.1 h.1.symm) (lt_of_le_of_ne hu.1 h.2.symm)
        linarith [hz'.1]
      rcases ht' with h | h
      · exact hxT (htx ▸ (h.symm ▸ (edgePoint_zero a b ▸ (hh ▸ hT))))
      · exact hyT (huy ▸ (h.symm ▸ (edgePoint_zero a b ▸ (hh ▸ hT))))
    · have hone : v = 1 := edgePoint_injective (adjacent_ne hab) (hh.trans (edgePoint_one a b).symm)
      have ht' : t = 1 ∨ u = 1 := by
        by_contra! h
        have hmax : max t u < 1 := max_lt (lt_of_le_of_ne ht.2 h.1) (lt_of_le_of_ne hu.2 h.2)
        linarith [hz'.2]
      rcases ht' with h | h
      · exact hxT (htx ▸ (h.symm ▸ (edgePoint_one a b ▸ (hh ▸ hT))))
      · exact hyT (huy ▸ (h.symm ▸ (edgePoint_one a b ▸ (hh ▸ hT))))

/-- One strict-lower point on the edge is enough to place its entire
closed image below the crossing. Any endpoint contact is allowed,
and no side classification of arbitrary plane points is assumed. -/
theorem edgeImage_subset_lower_of_strictLower_point {a b : Site} (hab : adjacent a b)
    (ha : sitePoint a ∈ exteriorBand s) (hb : sitePoint b ∈ exteriorBand s)
    {z : Plane} (hz : z ∈ edgeImage a b) (hzT : z ∉ r.trace) (hzU : z ∉ r.upperPlane) :
    edgeImage a b ⊆ r.upperPlaneᶜ := by
  intro x hx hu
  have hxT := (r.upperPlane_subset hu).2
  exact hzU (r.mem_upperPlane_of_joinedIn (r.joinedIn_offTrace_of_edgeImage hab ha hb hz hx hzT hxT) hu)

#print axioms sitePoint_mem_trace_iff_vertices
#print axioms edgeImage_subset_lower_of_strictLower_point

end KiwiLean.R404.Triangular.RectangleCrossing
