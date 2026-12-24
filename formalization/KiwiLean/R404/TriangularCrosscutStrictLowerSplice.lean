import KiwiLean.R404.TriangularCrosscutContactBracket
import KiwiLean.R404.TriangularCrosscutSideSplices

/-! R404: two actual open crosscuts which touch, one with a point
strictly below the other, give a literal open lower competitor.
This locates genuine consecutive contacts on the crossing and uses
the previously verified internal and one-sided splice constructions. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular.RectangleCrossing

variable {s : ℕ} (r : RectangleCrossing s)

theorem graphWalk_mem_support_of_vertex {U : Set Site} (h : r.vertices ⊆ U) {x : U}
    (hx : x.val ∈ r.vertices) : x ∈ (r.graphWalk h).support := by
  rw [graphWalk_support,supportList,List.mem_ofFn]
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,Subtype.ext hi⟩

theorem graphWalk_exists_index_of_vertex {U : Set Site} (h : r.vertices ⊆ U) {x : U}
    (hx : x.val ∈ r.vertices) :
    ∃ i, (r.graphWalk h).getVert i = x ∧ i ≤ (r.graphWalk h).length :=
  SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (r.graphWalk_mem_support_of_vertex h hx)

/-- The endpoints of the lower arc may have either order along the
old crossing. Choose the forward orientation before splicing. -/
theorem exists_lowerCompetitor_of_excursion_between_vertices (hs : 0 < s) {ω : Config}
    (ho : r.allOpen ω) {a b : (openSites ω ∩ attachmentRectangle s : Set Site)}
    (ha : a.val ∈ r.vertices) (hb : b.val ∈ r.vertices) (hne : a ≠ b)
    (q : (siteInducedGraph (openSites ω ∩ attachmentRectangle s)).Walk a b)
    (hq : q.IsPath) (hLower : graphWalkTrace q ⊆ r.upperPlaneᶜ)
    (hNew : ¬ graphWalkTrace q ⊆ r.trace)
    (hDis : ∀ x ∈ q.support, x.val ∈ r.vertices → x = a ∨ x = b)
    (hSide : ∀ x ∈ q.support, x.val.1 = (s : ℤ) ∨ x.val.1 = 2*(s : ℤ) → x.val ∈ r.vertices) :
    ∃ v : RectangleCrossing s, r.lowerCompetitor v ∧ v.allOpen ω := by
  let hu := r.vertices_subset_open_rectangle ho
  obtain ⟨i,hi,hiL⟩ := r.graphWalk_exists_index_of_vertex hu ha
  obtain ⟨j,hj,hjL⟩ := r.graphWalk_exists_index_of_vertex hu hb
  have hij : i ≠ j := by
    intro he
    apply hne
    exact hi.symm.trans (he ▸ hj)
  rcases lt_or_gt_of_ne hij with h | h
  · let Q := q.copy hi.symm hj.symm
    have hQT : graphWalkTrace Q = graphWalkTrace q := graphWalkTrace_copy q .. 
    refine r.exists_lowerCompetitor_of_internal_excursion hs ho h hjL Q ?_ ?_ ?_ ?_ ?_
    · simpa only [Q,SimpleGraph.Walk.isPath_copy] using hq
    · simpa only [hQT] using hLower
    · simpa only [hQT] using hNew
    · simpa only [Q,SimpleGraph.Walk.support_copy,hi,hj] using hDis
    · simpa only [Q,SimpleGraph.Walk.support_copy] using hSide
  · let Q := q.reverse.copy hj.symm hi.symm
    have hQT : graphWalkTrace Q = graphWalkTrace q :=
      (graphWalkTrace_copy q.reverse ..).trans (graphWalkTrace_reverse q)
    refine r.exists_lowerCompetitor_of_internal_excursion hs ho h hiL Q ?_ ?_ ?_ ?_ ?_
    · simpa only [Q,SimpleGraph.Walk.isPath_copy] using hq.reverse
    · simpa only [hQT] using hLower
    · simpa only [hQT] using hNew
    · simp only [Q,SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_reverse,List.mem_reverse,hj,hi]
      exact fun _ hx hx' => (hDis _ hx hx').symm
    · simpa only [Q,SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_reverse,List.mem_reverse]
        using hSide

theorem exists_lowerCompetitor_of_touch_and_strictLower_point (hs : 0 < s) {ω : Config}
    (hr : r.allOpen ω) {v : RectangleCrossing s} (hv : v.allOpen ω)
    (hTouch : (v.vertices ∩ r.vertices).Nonempty)
    {z : Plane} (hz : z ∈ v.trace) (hzT : z ∉ r.trace) (hzU : z ∉ r.upperPlane) :
    ∃ v' : RectangleCrossing s, r.lowerCompetitor v' ∧ v'.allOpen ω := by
  let U := openSites ω ∩ attachmentRectangle s
  let hrU : r.vertices ⊆ U := r.vertices_subset_open_rectangle hr
  let hvU : v.vertices ⊆ U := v.vertices_subset_open_rectangle hv
  let p := r.graphWalk hrU
  let w := v.graphWalk hvU
  let vl := (v.supportList hvU).head (v.supportList_ne_nil hvU)
  let vr := (v.supportList hvU).getLast (v.supportList_ne_nil hvU)
  let rl := (r.supportList hrU).head (r.supportList_ne_nil hrU)
  let rr := (r.supportList hrU).getLast (r.supportList_ne_nil hrU)
  have hvl : vl.val.1 = (s : ℤ) := by rw [show vl.val = v.path 0 from v.graphWalk_start_val hvU,v.left]
  have hvr : vr.val.1 = 2*(s : ℤ) := by rw [show vr.val = v.path (Fin.last (v.length+1)) from v.graphWalk_end_val hvU,v.right]
  have hrl : rl.val.1 = (s : ℤ) := by rw [show rl.val = r.path 0 from r.graphWalk_start_val hrU,r.left]
  have hrr : rr.val.1 = 2*(s : ℤ) := by rw [show rr.val = r.path (Fin.last (r.length+1)) from r.graphWalk_end_val hrU,r.right]
  have hw := v.graphWalk_isPath hvU
  have hzw : z ∈ graphWalkTrace w := by simpa only [w,graphWalkTrace_graphWalk] using hz
  rw [graphWalkTrace_indexed] at hzw
  obtain ⟨k,hk⟩ := mem_iUnion.mp hzw
  let P (n : ℕ) := (w.getVert n).val ∈ r.vertices
  have hP : ∃ n ≤ w.length, P n := by
    obtain ⟨x,hxv,hxr⟩ := hTouch
    let x' : U := ⟨x,hvU hxv⟩
    obtain ⟨n,he,hn⟩ := v.graphWalk_exists_index_of_vertex hvU (x := x') hxv
    exact ⟨n,hn,show (w.getVert n).val ∈ r.vertices from (congrArg Subtype.val he).symm ▸ hxr⟩
  obtain ⟨i,j,hiK,hjK,hjL,hi',hj',hcontacts,hmid⟩ := exists_contact_bracket P k.isLt hP
  have hij : i < j := by omega
  let q := SimpleGraphWalk.cut w i j hij.le
  have hq : q.IsPath := SimpleGraphWalk.cut_isPath w hw hij.le
  have hqZ : z ∈ graphWalkTrace q := SimpleGraphWalk.edgeImage_subset_trace_cut w hiK hjK hjL hk
  have hqNew : ¬ graphWalkTrace q ⊆ r.trace := fun h => hzT (h hqZ)
  have hqLower : graphWalkTrace q ⊆ r.upperPlaneᶜ := by
    apply r.graphWalkTrace_subset_lower_of_excursion inter_subset_right q ?_ hqZ hzT hzU
    intro n hn₀ hnL
    rw [show q.length = j-i from SimpleGraphWalk.cut_length w hij.le hjL] at hnL
    rw [SimpleGraphWalk.cut_getVert w hij.le hnL.le]
    exact hmid (i+n) (by omega) (by omega)
  have hQContact (x : U) (hx : x ∈ q.support) (hxr : x.val ∈ r.vertices) :
      x = w.getVert i ∨ x = w.getVert j := by
    obtain ⟨m,hm₁,hm₂,he⟩ := SimpleGraphWalk.mem_support_cut w hij.le hjL hx
    by_cases h : m = i
    · exact Or.inl (h ▸ he.symm)
    · by_cases h' : m = j
      · exact Or.inr (h' ▸ he.symm)
      · have hm : P m := by
          change (w.getVert m).val ∈ r.vertices
          rw [he]
          exact hxr
        exact (hmid m (by omega) (by omega) hm).elim
  have hQSide (x : U) (hx : x ∈ q.support) (hxs : x.val.1 = (s : ℤ) ∨ x.val.1 = 2*(s : ℤ)) :
      x = vl ∨ x = vr := by
    obtain ⟨m,_,_,rfl⟩ := SimpleGraphWalk.mem_support_cut w hij.le hjL hx
    exact v.graphWalk_sideOnly hvU _ (w.getVert_mem_support m) hxs
  have hQLeft (x : U) (hx : x ∈ q.support) (hxL : x = vl) :
      x = w.getVert i := by
    obtain ⟨m,hm₁,hm₂,he⟩ := SimpleGraphWalk.mem_support_cut w hij.le hjL hx
    have hM : m = 0 := path_getVert_injective_on_length hw (hm₂.trans hjL) (Nat.zero_le _)
      (he.trans (hxL.trans w.getVert_zero.symm))
    exact he.symm.trans (congrArg w.getVert (show m = i by omega))
  have hQRight (x : U) (hx : x ∈ q.support) (hxR : x = vr) :
      x = w.getVert j := by
    obtain ⟨m,hm₁,hm₂,he⟩ := SimpleGraphWalk.mem_support_cut w hij.le hjL hx
    have hM : m = w.length := path_getVert_injective_on_length hw (hm₂.trans hjL) le_rfl
      (he.trans (hxR.trans w.getVert_length.symm))
    exact he.symm.trans (congrArg w.getVert (show m = j by omega))
  by_cases hiP : P i
  · by_cases hjP : P j
    · have hne : w.getVert i ≠ w.getVert j := by
        intro he
        exact hij.ne (path_getVert_injective_on_length hw (hij.le.trans hjL) hjL he)
      refine r.exists_lowerCompetitor_of_excursion_between_vertices hs hr hiP hjP hne
        q hq hqLower hqNew hQContact ?_
      intro x hx hxS
      rcases hQSide x hx hxS with h | h
      · exact (congrArg Subtype.val (hQLeft x hx h)).symm ▸ hiP
      · exact (congrArg Subtype.val (hQRight x hx h)).symm ▸ hjP
    · have hJN : j = w.length := hj'.resolve_left hjP
      have hEnd : w.getVert j = vr := hJN.symm ▸ w.getVert_length
      let Q := q.copy rfl hEnd
      have hQT : graphWalkTrace Q = graphWalkTrace q := graphWalkTrace_copy q ..
      refine r.exists_lowerCompetitor_of_final_excursion hs hr
        (i := (r.graphWalk_exists_index_of_vertex hrU hiP).choose)
        (r.graphWalk_exists_index_of_vertex hrU hiP).choose_spec.2 hvr
        (Q.copy (r.graphWalk_exists_index_of_vertex hrU hiP).choose_spec.1.symm rfl) ?_ ?_ ?_ ?_ ?_
      · simpa only [Q,SimpleGraph.Walk.isPath_copy] using hq
      · simpa only [graphWalkTrace_copy,hQT] using hqLower
      · simpa only [graphWalkTrace_copy,hQT] using hqNew
      · intro x hx hxr
        have hxQ : x ∈ q.support := by simpa only [Q,SimpleGraph.Walk.support_copy] using hx
        have he := (hQContact x hxQ hxr).resolve_right (fun h => hjP (by
          change (w.getVert j).val ∈ r.vertices
          rw [← h]
          exact hxr))
        exact he.trans (r.graphWalk_exists_index_of_vertex hrU hiP).choose_spec.1.symm
      · intro x hx hxS
        have hxQ : x ∈ q.support := by simpa only [Q,SimpleGraph.Walk.support_copy] using hx
        rcases hQSide x hxQ hxS with h | h
        · have he := hQLeft x hxQ h
          have hxr : x.val ∈ r.vertices := by rw [he]; exact hiP
          have hX : x.val.1 = (s : ℤ) := h ▸ hvl
          rcases r.graphWalk_sideOnly hrU x (r.graphWalk_mem_support_of_vertex hrU hxr) (Or.inl hX) with hL | hR
          · exact Or.inl hL
          · have hh : x.val.1 = 2*(s : ℤ) := hR ▸ hrr
            omega
        · exact Or.inr h
  · have hi0 : i = 0 := hi'.resolve_left hiP
    have hjP : P j := hcontacts.resolve_left hiP
    have hStart : w.getVert i = vl := hi0.symm ▸ w.getVert_zero
    let Q := q.copy hStart rfl
    have hQT : graphWalkTrace Q = graphWalkTrace q := graphWalkTrace_copy q ..
    refine r.exists_lowerCompetitor_of_initial_excursion hs hr
      (j := (r.graphWalk_exists_index_of_vertex hrU hjP).choose)
      (r.graphWalk_exists_index_of_vertex hrU hjP).choose_spec.2 hvl
      (Q.copy rfl (r.graphWalk_exists_index_of_vertex hrU hjP).choose_spec.1.symm) ?_ ?_ ?_ ?_ ?_
    · simpa only [Q,SimpleGraph.Walk.isPath_copy] using hq
    · simpa only [graphWalkTrace_copy,hQT] using hqLower
    · simpa only [graphWalkTrace_copy,hQT] using hqNew
    · intro x hx hxr
      have hxQ : x ∈ q.support := by simpa only [Q,SimpleGraph.Walk.support_copy] using hx
      have he := (hQContact x hxQ hxr).resolve_left (fun h => hiP (by
        change (w.getVert i).val ∈ r.vertices
        rw [← h]
        exact hxr))
      exact he.trans (r.graphWalk_exists_index_of_vertex hrU hjP).choose_spec.1.symm
    · intro x hx hxS
      have hxQ : x ∈ q.support := by simpa only [Q,SimpleGraph.Walk.support_copy] using hx
      rcases hQSide x hxQ hxS with h | h
      · exact Or.inl h
      · have he := hQRight x hxQ h
        have hxr : x.val ∈ r.vertices := by rw [he]; exact hjP
        have hX : x.val.1 = 2*(s : ℤ) := h ▸ hvr
        rcases r.graphWalk_sideOnly hrU x (r.graphWalk_mem_support_of_vertex hrU hxr) (Or.inr hX) with hL | hR
        · have hh : x.val.1 = (s : ℤ) := hL ▸ hrl
          omega
        · exact Or.inr hR

#print axioms exists_lowerCompetitor_of_touch_and_strictLower_point

end KiwiLean.R404.Triangular.RectangleCrossing
