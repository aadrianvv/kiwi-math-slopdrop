import KiwiLean.R404.TriangularCrosscutGraphWalk

/-! R404: splicing in a lower excursion between two distinct shared
vertices of a crossing. The result is a genuinely new simple open
crosscut, with literal trace everywhere in the closed lower region.
The hypotheses describe the excursion itself, not the desired
replacement crossing. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

theorem path_start_not_mem_support_tail {U : Set Site} {a b : U}
    {p : (siteInducedGraph U).Walk a b} (hp : p.IsPath) :
    a ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons h q =>
    simpa only [SimpleGraph.Walk.support_cons,List.tail_cons] using
      (List.nodup_cons.mp hp.support_nodup).1

theorem path_getVert_injective_on_length {U : Set Site} {a b : U}
    {p : (siteInducedGraph U).Walk a b} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (he : p.getVert i = p.getVert j) : i = j := by
  rw [p.getVert_eq_support_getElem hi,p.getVert_eq_support_getElem hj] at he
  exact hp.support_nodup.getElem_inj_iff.mp he

namespace RectangleCrossing

variable {s : ℕ} (r : RectangleCrossing s)

theorem graphWalk_vertex {U : Set Site} (h : r.vertices ⊆ U) {x : U}
    (hx : x ∈ (r.graphWalk h).support) : x.val ∈ r.vertices := by
  rw [graphWalk_support,supportList,List.mem_ofFn] at hx
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,congrArg Subtype.val hi⟩

theorem graphWalk_start_val {U : Set Site} (h : r.vertices ⊆ U) :
    ((r.supportList h).head (r.supportList_ne_nil h)).val = r.path 0 := by
  have he := r.graphWalk_getVert h 0 (by omega)
  rw [SimpleGraph.Walk.getVert_zero] at he
  exact he.trans (congrArg r.path (Fin.ext (by simp)))

theorem graphWalk_end_val {U : Set Site} (h : r.vertices ⊆ U) :
    ((r.supportList h).getLast (r.supportList_ne_nil h)).val = r.path (Fin.last (r.length+1)) := by
  have he := r.graphWalk_getVert h (r.graphWalk h).length (by rw [r.graphWalk_length]; omega)
  rw [SimpleGraph.Walk.getVert_length] at he
  exact he.trans (congrArg r.path (Fin.ext (r.graphWalk_length h)))

theorem graphWalk_sideOnly {U : Set Site} (h : r.vertices ⊆ U) (x : U)
    (hx : x ∈ (r.graphWalk h).support)
    (hs : x.val.1 = (s : ℤ) ∨ x.val.1 = 2*(s : ℤ)) :
    x = (r.supportList h).head (r.supportList_ne_nil h) ∨
      x = (r.supportList h).getLast (r.supportList_ne_nil h) := by
  obtain ⟨i,hi⟩ := r.graphWalk_vertex h hx
  rcases r.sideOnly i (hi ▸ hs) with hi' | hi'
  · exact Or.inl (Subtype.ext (by rw [r.graphWalk_start_val h,← hi,hi']))
  · exact Or.inr (Subtype.ext (by rw [r.graphWalk_end_val h,← hi,hi']))

theorem vertices_subset_open_rectangle {ω : Config} (ho : r.allOpen ω) :
    r.vertices ⊆ openSites ω ∩ attachmentRectangle s := fun x hx =>
  ⟨ho hx,by obtain ⟨k,rfl⟩ := hx; exact r.inside k⟩

/-- Lower excursion splice between two contacts, in the order of
the original crossing. The new arc's support meets the old crossing
only at its endpoints, and contributes an actual new trace point. -/
theorem exists_lowerCompetitor_of_internal_excursion (hs : 0 < s) {ω : Config} (ho : r.allOpen ω)
    {i j : ℕ} (hij : i < j)
    (hj : j ≤ (r.graphWalk (U := openSites ω ∩ attachmentRectangle s)
      (r.vertices_subset_open_rectangle ho)).length)
    (q : (siteInducedGraph (openSites ω ∩ attachmentRectangle s)).Walk
      ((r.graphWalk (r.vertices_subset_open_rectangle ho)).getVert i)
      ((r.graphWalk (r.vertices_subset_open_rectangle ho)).getVert j))
    (hq : q.IsPath)
    (hLower : graphWalkTrace q ⊆ r.upperPlaneᶜ) (hnew : ¬ graphWalkTrace q ⊆ r.trace)
    (hdis : ∀ x ∈ q.support, x.val ∈ r.vertices →
      x = (r.graphWalk (r.vertices_subset_open_rectangle ho)).getVert i ∨
      x = (r.graphWalk (r.vertices_subset_open_rectangle ho)).getVert j)
    (hside : ∀ x ∈ q.support, x.val.1 = (s : ℤ) ∨ x.val.1 = 2*(s : ℤ) → x.val ∈ r.vertices) :
    ∃ v : RectangleCrossing s, r.lowerCompetitor v ∧ v.allOpen ω := by
  let U := openSites ω ∩ attachmentRectangle s
  let hu : r.vertices ⊆ U := r.vertices_subset_open_rectangle ho
  let p := r.graphWalk hu
  change j ≤ p.length at hj
  let l := p.take i
  let u := p.drop j
  let w := (l.append q).append u
  have hp := r.graphWalk_isPath hu
  have hi : i ≤ p.length := hij.le.trans hj
  have hl (x : U) (hx : x ∈ l.support) :
      ∃ k ≤ i, p.getVert k = x := by
    obtain ⟨k,hk,hk'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    have hk₁ : k ≤ i := by
      simpa only [l,SimpleGraph.Walk.take_length,inf_eq_left.mpr hi] using hk'
    have hke : l.getVert k = p.getVert k := by
      simp only [l,SimpleGraph.Walk.take_getVert,inf_eq_right.mpr hk₁]
    exact ⟨k,hk₁,hke.symm.trans hk⟩
  have hr (x : U) (hx : x ∈ u.support) :
      ∃ k ≤ p.length, j ≤ k ∧ p.getVert k = x := by
    obtain ⟨k,hk,hk'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    refine ⟨j+k,?_,by omega,?_⟩
    · rw [show u.length = p.length-j from SimpleGraph.Walk.drop_length _ _] at hk'
      omega
    · simpa only [u,SimpleGraph.Walk.drop_getVert] using hk
  have hLorig (x : U) (hx : x ∈ l.support) : x ∈ p.support := by
    obtain ⟨k,_,rfl⟩ := hl x hx
    exact p.getVert_mem_support _
  have hRorig (x : U) (hx : x ∈ u.support) : x ∈ p.support := by
    obtain ⟨k,_,_,rfl⟩ := hr x hx
    exact p.getVert_mem_support _
  have hlq : (l.append q).IsPath := by
    refine (SimpleGraph.Walk.isPath_append ..).mpr ⟨hp.take i,hq.tail,?_⟩
    intro x hxl hxq
    have ho' := r.graphWalk_vertex hu (hLorig x hxl)
    rcases hdis x (List.mem_of_mem_tail hxq) ho' with he | he
    · exact path_start_not_mem_support_tail hq (he ▸ hxq)
    · obtain ⟨k,hki,hkx⟩ := hl x hxl
      have hk : k = j := path_getVert_injective_on_length hp (hki.trans hi) hj (hkx.trans he)
      omega
  have hw : w.IsPath := by
    refine (SimpleGraph.Walk.isPath_append ..).mpr ⟨hlq,(hp.drop j).tail,?_⟩
    intro x hxW hxU
    obtain ⟨k,hk,hkj,he⟩ := hr x (List.mem_of_mem_tail hxU)
    rcases (SimpleGraph.Walk.mem_support_append_iff ..).mp hxW with hxL | hxQ
    · obtain ⟨m,hm,hmx⟩ := hl x hxL
      have hh := path_getVert_injective_on_length hp (hm.trans hi) hk (hmx.trans he.symm)
      omega
    · rcases hdis x hxQ (r.graphWalk_vertex hu (hRorig x (List.mem_of_mem_tail hxU))) with h | h
      · have hh := path_getVert_injective_on_length hp hk hi (he.trans h)
        omega
      · exact path_start_not_mem_support_tail (hp.drop j) (h ▸ hxU)
  have hWside (x : U) (hx : x ∈ w.support)
      (hxSide : x.val.1 = (s : ℤ) ∨ x.val.1 = 2*(s : ℤ)) :
      x = (r.supportList hu).head (r.supportList_ne_nil hu) ∨
      x = (r.supportList hu).getLast (r.supportList_ne_nil hu) := by
    apply r.graphWalk_sideOnly hu x _ hxSide
    rcases (SimpleGraph.Walk.mem_support_append_iff ..).mp hx with h | h
    · rcases (SimpleGraph.Walk.mem_support_append_iff ..).mp h with h | h
      · exact hLorig x h
      · rcases hdis x h (hside x h hxSide) with h' | h'
        · exact h'.symm ▸ p.getVert_mem_support i
        · exact h'.symm ▸ p.getVert_mem_support j
    · exact hRorig x h
  have hA : ((r.supportList hu).head (r.supportList_ne_nil hu)).val.1 = (s : ℤ) := by
    rw [r.graphWalk_start_val hu,r.left]
  have hB : ((r.supportList hu).getLast (r.supportList_ne_nil hu)).val.1 = 2*(s : ℤ) := by
    rw [r.graphWalk_end_val hu,r.right]
  obtain ⟨v,hv,hvTrace,hvStart,_⟩ := of_graphWalk (U := U) inter_subset_right hs hA hB w hw hWside
  have hT : graphWalkTrace w = (graphWalkTrace l ∪ graphWalkTrace q) ∪ graphWalkTrace u := by
    change graphWalkTrace ((l.append q).append u) = _
    rw [graphWalkTrace_append,graphWalkTrace_append]
  have hP : graphWalkTrace p ⊆ r.upperPlaneᶜ := by
    rw [graphWalkTrace_graphWalk]
    exact fun x hx huP => (r.upperPlane_subset huP).2 hx
  refine ⟨v,⟨?_,?_,?_⟩,hv.trans inter_subset_left⟩
  · intro he
    apply hnew
    intro x hx
    rw [← he,hvTrace,hT]
    exact Or.inl (Or.inr hx)
  · rw [hvTrace,hT]
    exact union_subset
      (union_subset ((graphWalkTrace_take_subset p i).trans hP) hLower)
      ((graphWalkTrace_drop_subset p j).trans hP)
  · refine ⟨v.path 0,⟨0,rfl⟩,?_⟩
    rw [hvStart,r.graphWalk_start_val hu]
    exact ⟨0,rfl⟩

#print axioms exists_lowerCompetitor_of_internal_excursion

end RectangleCrossing
end KiwiLean.R404.Triangular
