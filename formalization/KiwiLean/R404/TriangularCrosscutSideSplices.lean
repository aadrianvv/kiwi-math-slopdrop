import KiwiLean.R404.TriangularCrosscutInternalSplice

/-! R404: initial and terminal lower excursions can also splice into
the literal crosscut. The old side vertex dropped by the splice is
proved not to remain an intermediate side contact. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular.RectangleCrossing

variable {s : ℕ} (r : RectangleCrossing s)

theorem exists_lowerCompetitor_of_initial_excursion (hs : 0 < s) {ω : Config}
    (ho : r.allOpen ω) {j : ℕ}
    (hj : j ≤ (r.graphWalk (r.vertices_subset_open_rectangle ho)).length)
    {a : (openSites ω ∩ attachmentRectangle s : Set Site)} (ha : a.val.1 = (s : ℤ))
    (q : (siteInducedGraph (openSites ω ∩ attachmentRectangle s)).Walk a
      ((r.graphWalk (r.vertices_subset_open_rectangle ho)).getVert j))
    (hq : q.IsPath) (hLower : graphWalkTrace q ⊆ r.upperPlaneᶜ)
    (hnew : ¬ graphWalkTrace q ⊆ r.trace)
    (hdis : ∀ x ∈ q.support, x.val ∈ r.vertices →
      x = (r.graphWalk (r.vertices_subset_open_rectangle ho)).getVert j)
    (hside : ∀ x ∈ q.support, x.val.1 = (s : ℤ) ∨ x.val.1 = 2*(s : ℤ) →
      x = a ∨ x = (r.supportList (r.vertices_subset_open_rectangle ho)).getLast
        (r.supportList_ne_nil (r.vertices_subset_open_rectangle ho))) :
    ∃ v : RectangleCrossing s, r.lowerCompetitor v ∧ v.allOpen ω := by
  let U := openSites ω ∩ attachmentRectangle s
  let hu : r.vertices ⊆ U := r.vertices_subset_open_rectangle ho
  let p := r.graphWalk hu
  let u := p.drop j
  let w := q.append u
  change j ≤ p.length at hj
  have hp := r.graphWalk_isPath hu
  have hr (x : U) (hx : x ∈ u.support) :
      ∃ k ≤ p.length, j ≤ k ∧ p.getVert k = x := by
    obtain ⟨k,hk,hk'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    refine ⟨j+k,?_,by omega,?_⟩
    · rw [show u.length = p.length-j from SimpleGraph.Walk.drop_length _ _] at hk'
      omega
    · simpa only [u,SimpleGraph.Walk.drop_getVert] using hk
  have hrOrig (x : U) (hx : x ∈ u.support) : x ∈ p.support := by
    obtain ⟨k,_,_,rfl⟩ := hr x hx
    exact p.getVert_mem_support _
  have hw : w.IsPath := by
    refine (SimpleGraph.Walk.isPath_append ..).mpr ⟨hq,(hp.drop j).tail,?_⟩
    intro x hQ hU
    have h := hdis x hQ (r.graphWalk_vertex hu (hrOrig x (List.mem_of_mem_tail hU)))
    exact path_start_not_mem_support_tail (hp.drop j) (h ▸ hU)
  have hWside (x : U) (hx : x ∈ w.support)
      (hxSide : x.val.1 = (s : ℤ) ∨ x.val.1 = 2*(s : ℤ)) :
      x = a ∨ x = (r.supportList hu).getLast (r.supportList_ne_nil hu) := by
    rcases (SimpleGraph.Walk.mem_support_append_iff ..).mp hx with h | h
    · exact hside x h hxSide
    · rcases r.graphWalk_sideOnly hu x (hrOrig x h) hxSide with h' | h'
      · obtain ⟨k,hk,hkj,he⟩ := hr x h
        have hK := path_getVert_injective_on_length hp hk (Nat.zero_le _)
          (he.trans (h'.trans p.getVert_zero.symm))
        have hJ : j = 0 := by omega
        have hEnd : x = p.getVert j := he.symm.trans (congrArg p.getVert (hK.trans hJ.symm))
        exact hside x (hEnd.symm ▸ q.end_mem_support) hxSide
      · exact Or.inr h'
  have hb : ((r.supportList hu).getLast (r.supportList_ne_nil hu)).val.1 = 2*(s : ℤ) := by
    rw [r.graphWalk_end_val hu,r.right]
  obtain ⟨v,hv,hvTrace,_,hvSupport⟩ := of_graphWalk (U := U) inter_subset_right hs ha hb w hw hWside
  have hT : graphWalkTrace w = graphWalkTrace q ∪ graphWalkTrace u :=
    graphWalkTrace_append q u
  have hP : graphWalkTrace p ⊆ r.upperPlaneᶜ := by
    rw [graphWalkTrace_graphWalk]
    exact fun x hx huP => (r.upperPlane_subset huP).2 hx
  refine ⟨v,⟨?_,?_,?_⟩,hv.trans inter_subset_left⟩
  · intro he
    apply hnew
    intro x hx
    rw [← he,hvTrace,hT]
    exact Or.inl hx
  · rw [hvTrace,hT]
    exact union_subset hLower ((graphWalkTrace_drop_subset p j).trans hP)
  · refine ⟨(p.getVert j).val,hvSupport _ ?_,r.graphWalk_vertex hu (p.getVert_mem_support j)⟩
    exact SimpleGraph.Walk.support_subset_support_append_left q u q.end_mem_support

theorem exists_lowerCompetitor_of_final_excursion (hs : 0 < s) {ω : Config}
    (ho : r.allOpen ω) {i : ℕ}
    (hi : i ≤ (r.graphWalk (r.vertices_subset_open_rectangle ho)).length)
    {b : (openSites ω ∩ attachmentRectangle s : Set Site)} (hb : b.val.1 = 2*(s : ℤ))
    (q : (siteInducedGraph (openSites ω ∩ attachmentRectangle s)).Walk
      ((r.graphWalk (r.vertices_subset_open_rectangle ho)).getVert i) b)
    (hq : q.IsPath) (hLower : graphWalkTrace q ⊆ r.upperPlaneᶜ)
    (hnew : ¬ graphWalkTrace q ⊆ r.trace)
    (hdis : ∀ x ∈ q.support, x.val ∈ r.vertices →
      x = (r.graphWalk (r.vertices_subset_open_rectangle ho)).getVert i)
    (hside : ∀ x ∈ q.support, x.val.1 = (s : ℤ) ∨ x.val.1 = 2*(s : ℤ) →
      x = (r.supportList (r.vertices_subset_open_rectangle ho)).head
        (r.supportList_ne_nil (r.vertices_subset_open_rectangle ho)) ∨ x = b) :
    ∃ v : RectangleCrossing s, r.lowerCompetitor v ∧ v.allOpen ω := by
  let U := openSites ω ∩ attachmentRectangle s
  let hu : r.vertices ⊆ U := r.vertices_subset_open_rectangle ho
  let p := r.graphWalk hu
  let l := p.take i
  let w := l.append q
  change i ≤ p.length at hi
  have hp := r.graphWalk_isPath hu
  have hl (x : U) (hx : x ∈ l.support) :
      ∃ k ≤ i, p.getVert k = x := by
    obtain ⟨k,hk,hk'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    have hk₁ : k ≤ i := by
      simpa only [l,SimpleGraph.Walk.take_length,inf_eq_left.mpr hi] using hk'
    have hke : l.getVert k = p.getVert k := by
      simp only [l,SimpleGraph.Walk.take_getVert,inf_eq_right.mpr hk₁]
    exact ⟨k,hk₁,hke.symm.trans hk⟩
  have hlOrig (x : U) (hx : x ∈ l.support) : x ∈ p.support := by
    obtain ⟨k,_,rfl⟩ := hl x hx
    exact p.getVert_mem_support _
  have hw : w.IsPath := by
    refine (SimpleGraph.Walk.isPath_append ..).mpr ⟨hp.take i,hq.tail,?_⟩
    intro x hL hQ
    have h := hdis x (List.mem_of_mem_tail hQ) (r.graphWalk_vertex hu (hlOrig x hL))
    exact path_start_not_mem_support_tail hq (h ▸ hQ)
  have hWside (x : U) (hx : x ∈ w.support)
      (hxSide : x.val.1 = (s : ℤ) ∨ x.val.1 = 2*(s : ℤ)) :
      x = (r.supportList hu).head (r.supportList_ne_nil hu) ∨ x = b := by
    rcases (SimpleGraph.Walk.mem_support_append_iff ..).mp hx with h | h
    · rcases r.graphWalk_sideOnly hu x (hlOrig x h) hxSide with h' | h'
      · exact Or.inl h'
      · obtain ⟨k,hk,he⟩ := hl x h
        have hK := path_getVert_injective_on_length hp (hk.trans hi) le_rfl
          (he.trans (h'.trans p.getVert_length.symm))
        change k = p.length at hK
        have hI : i = p.length := by omega
        have hStart : x = p.getVert i := he.symm.trans (congrArg p.getVert (hK.trans hI.symm))
        exact hside x (hStart.symm ▸ q.start_mem_support) hxSide
    · exact hside x h hxSide
  have ha : ((r.supportList hu).head (r.supportList_ne_nil hu)).val.1 = (s : ℤ) := by
    rw [r.graphWalk_start_val hu,r.left]
  obtain ⟨v,hv,hvTrace,_,hvSupport⟩ := of_graphWalk (U := U) inter_subset_right hs ha hb w hw hWside
  have hT : graphWalkTrace w = graphWalkTrace l ∪ graphWalkTrace q := graphWalkTrace_append l q
  have hP : graphWalkTrace p ⊆ r.upperPlaneᶜ := by
    rw [graphWalkTrace_graphWalk]
    exact fun x hx huP => (r.upperPlane_subset huP).2 hx
  refine ⟨v,⟨?_,?_,?_⟩,hv.trans inter_subset_left⟩
  · intro he
    apply hnew
    intro x hx
    rw [← he,hvTrace,hT]
    exact Or.inr hx
  · rw [hvTrace,hT]
    exact union_subset ((graphWalkTrace_take_subset p i).trans hP) hLower
  · refine ⟨(p.getVert i).val,hvSupport _ ?_,r.graphWalk_vertex hu (p.getVert_mem_support i)⟩
    exact SimpleGraph.Walk.support_subset_support_append_right l q q.start_mem_support

#print axioms exists_lowerCompetitor_of_initial_excursion
#print axioms exists_lowerCompetitor_of_final_excursion

end KiwiLean.R404.Triangular.RectangleCrossing
