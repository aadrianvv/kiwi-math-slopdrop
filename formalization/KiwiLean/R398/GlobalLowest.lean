import KiwiLean.R398.CrosscutSeparation
import KiwiLean.R398.CriticalHarris
import KiwiLean.R404.TriangularClosedCrossingBlocks

/-! The global lowest crossing of an arbitrary allowed discrete
board in the slab (including skew boards). Its exact finite record
depends only on the chosen crossing and the sites on its lower
side, so the upper-side Bernoulli variables are genuinely fresh. -/

namespace KiwiLean.R404.Triangular.RectangleCrossing

open Set Relation MeasureTheory
open scoped Classical
noncomputable section

variable {s : ℕ}

private theorem sides (hs : 0 < s) : CrosscutTwoSides s :=
  fun r => ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩

def onBoardLowest (r : RectangleCrossing s) (D : Set Site) : Set Config :=
  {ω | r.vertices ⊆ D ∧ r.allOpen ω ∧ ¬∃ v : RectangleCrossing s,
    v.vertices ⊆ D ∧ v.trace ≠ r.trace ∧ v.trace ⊆ r.upperPlaneᶜ ∧ v.allOpen ω}

theorem upperPlane_ssubset_of_lowerTrace (r : RectangleCrossing s)
    (access : CrosscutTraceAccessible s) {v : RectangleCrossing s} (ne : v.trace ≠ r.trace)
    (below : v.trace ⊆ r.upperPlaneᶜ) : r.upperPlane ⊂ v.upperPlane := by
  apply lt_of_le_not_ge (r.upperPlane_mono_of_lowerTrace below)
  intro h
  have e := Subset.antisymm (r.upperPlane_mono_of_lowerTrace below) h
  exact ne (by rw [r.trace_eq_relative_upperFrontier access,v.trace_eq_relative_upperFrontier access,e])

theorem exists_onBoardLowest (hs : 0 < s) {D : Set Site} {ω : Config} {r : RectangleCrossing s}
    (hd : r.vertices ⊆ D) (hw : r.allOpen ω) : ∃ v : RectangleCrossing s, ω ∈ v.onBoardLowest D := by
  let S : Set (RectangleCrossing s) := {v | v.vertices ⊆ D ∧ v.allOpen ω}
  obtain ⟨v,hv,m⟩ := Set.Finite.exists_maximalFor
    (fun q : RectangleCrossing s => q.upperPlane) S (Set.toFinite S) ⟨r,hd,hw⟩
  refine ⟨v,hv.1,hv.2,?_⟩
  rintro ⟨q,hD,hne,hl,hOpen⟩
  have h := v.upperPlane_ssubset_of_lowerTrace (sides hs).accessible hne hl
  exact (not_le_of_gt h) (m (show q ∈ S from ⟨hD,hOpen⟩) h.le)

theorem onBoardLowest_local (r : RectangleCrossing s) (D : Set Site) :
    R398.Arm.SiteLocal (D ∩ r.lowerSites) (r.onBoardLowest D) := by
  intro ω ν he
  have read {ω' ν' : Config} (he' : ∀ x ∈ D ∩ r.lowerSites, ω' x = ν' x)
      (g : RectangleCrossing s) (hD : g.vertices ⊆ D) (hL : g.vertices ⊆ r.lowerSites) :
      g.allOpen ω' → g.allOpen ν' :=
    fun h x hx => (he' x ⟨hD hx,hL hx⟩).symm.trans (h hx)
  have transfer {ω' ν' : Config} (he' : ∀ x ∈ D ∩ r.lowerSites, ω' x = ν' x) :
      ω' ∈ r.onBoardLowest D → ν' ∈ r.onBoardLowest D := by
    rintro ⟨hD,hOpen,hn⟩
    refine ⟨hD,read he' r hD r.vertices_subset_lowerSites hOpen,?_⟩
    rintro ⟨g,hgD,hgneq,hgL,hgo⟩
    have hg : g.vertices ⊆ r.lowerSites := fun x hx =>
      hgL ((g.sitePoint_mem_trace_iff_vertices x).mpr hx)
    exact hn ⟨g,hgD,hgneq,hgL,read (fun x hx => (he' x hx).symm) g hgD hg hgo⟩
  exact ⟨transfer he,transfer (fun x hx => (he x hx).symm)⟩

private def boardColors (D : Set Site) (ω : Config) : Config := fun x =>
  if x ∈ D then ω x else false

private theorem allOpen_boardColors (r : RectangleCrossing s) (D : Set Site) (ω : Config) :
    r.allOpen (boardColors D ω) ↔ r.vertices ⊆ D ∧ r.allOpen ω := by
  constructor
  · intro h
    have hD (x : Site) (hx : x ∈ r.vertices) : x ∈ D := by
      by_contra hn
      have hh : boardColors D ω x = true := h hx
      rw [boardColors,ite_eq_right hn] at hh
      exact Bool.false_ne_true hh
    refine ⟨hD,fun x hx => ?_⟩
    have hh : boardColors D ω x = true := h hx
    rw [boardColors,ite_eq_left (hD x hx)] at hh
    exact hh
  · rintro ⟨hd,h⟩ x hx
    change boardColors D ω x = true
    rw [boardColors,ite_eq_left (hd hx)]
    exact h hx

private theorem of_onBoardLowest {r : RectangleCrossing s} {D : Set Site} {ω : Config}
    (h : ω ∈ r.onBoardLowest D) : boardColors D ω ∈ r.representativeEvent := by
  refine ⟨(r.allOpen_boardColors D ω).mpr ⟨h.1,h.2.1⟩,?_⟩
  rintro ⟨v,hv,hvo⟩
  obtain ⟨hD,ho⟩ := (v.allOpen_boardColors D ω).mp hvo
  exact h.2.2 ⟨v,hD,hv.1,hv.2.1,ho⟩

theorem vertex_eq_left_of_on_wall (r : RectangleCrossing s) (hs : 0 < s)
    {z : Site} (hz : z ∈ r.vertices) (h : z.1 = (s:ℤ)) : z = r.path 0 := by
  obtain ⟨i,rfl⟩ := hz
  rcases r.sideOnly i (Or.inl h) with h'|h'
  · rw [h']
  · rw [h',r.right] at h
    omega

theorem vertex_eq_right_of_on_wall (r : RectangleCrossing s) (hs : 0 < s)
    {z : Site} (hz : z ∈ r.vertices) (h : z.1 = 2*(s:ℤ)) : z = r.path (Fin.last (r.length+1)) := by
  obtain ⟨i,rfl⟩ := hz
  rcases r.sideOnly i (Or.inr h) with h'|h'
  · rw [h',r.left] at h
    omega
  · rw [h']

private theorem traceDisjoint_of_vertices (r q : RectangleCrossing s)
    (hd : Disjoint r.vertices q.vertices) : Disjoint r.trace q.trace := by
  apply Set.disjoint_left.mpr
  intro z hz hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  obtain ⟨x,hi',hj'⟩ := adjacent_edge_images_nonempty_implies_common_site (r.edge i) (q.edge j)
    ⟨z,hi,hj⟩
  simp only [mem_insert_iff,mem_singleton_iff] at hi' hj'
  exact Set.disjoint_left.mp hd (hi'.elim (fun h => ⟨i.castSucc,h.symm⟩) (fun h => ⟨i.succ,h.symm⟩))
    (hj'.elim (fun h => ⟨j.castSucc,h.symm⟩) (fun h => ⟨j.succ,h.symm⟩))

private theorem joined_onWall (r : RectangleCrossing s) {x : Site} (a : ℤ)
    (hWall : (s:ℤ) ≤ x.1 ∧ x.1 ≤ 2*(s:ℤ))
    (off : ∀ z ∈ r.vertices, z.1 = x.1 → z.2 ∉ Icc (min x.2 a) (max x.2 a)) :
    JoinedIn (exteriorBand s ∩ r.traceᶜ) (sitePoint x) (sitePoint (x.1,a)) := by
  let W : Set Site := ({x.1} : Set ℤ) ×ˢ Icc (min x.2 a) (max x.2 a)
  have walk : Walk W x (x.1,a) := by
    have h : Walk W (x.1,x.2) (x.1,a) :=
      walk_integer_column (mem_singleton _) ⟨min_le_left _ _,le_max_left _ _⟩
        ⟨min_le_right _ _,le_max_right _ _⟩
    exact (Prod.eta x) ▸ h
  apply r.joinedIn_of_disjoint_walk _ _ walk
  · intro z hz
    have hh : z.1 = x.1 := hz.1
    change (s:ℝ) ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ 2*(s:ℝ)
    rw [hh]
    exact_mod_cast hWall
  · exact Set.disjoint_left.mpr fun z hz hv => off z hv hz.1 hz.2

theorem left_wall_below (r : RectangleCrossing s) (hs : 0 < s) {x : Site}
    (hx : x.1 = (s:ℤ)) (hy : x.2 < (r.path 0).2) : sitePoint x ∈ r.lowerPlane := by
  let a := min x.2 (-(3*(s:ℤ))-1)
  have ha : a ≤ x.2 := min_le_left _ _
  have low : (a:ℝ) < -(3*(s:ℝ)) := by
    exact_mod_cast ((min_le_right x.2 (-(3*(s:ℤ))-1)).trans_lt (by omega))
  refine ⟨sitePoint (x.1,a),low,r.joined_onWall a (by omega) ?_⟩
  intro z hz h
  have e := r.vertex_eq_left_of_on_wall hs hz (h.trans hx)
  rw [max_eq_left ha,e]
  exact fun H => (not_le_of_gt hy) H.2

theorem right_wall_above (r : RectangleCrossing s) (hs : 0 < s) {x : Site}
    (hx : x.1 = 2*(s:ℤ)) (hy : (r.path (Fin.last (r.length+1))).2 < x.2) :
    sitePoint x ∈ r.upperPlane := by
  let a := max x.2 (3*(s:ℤ)+1)
  have ha : x.2 ≤ a := le_max_left _ _
  have high : 3*(s:ℝ) < (a:ℝ) := by
    exact_mod_cast ((show 3*(s:ℤ) < 3*(s:ℤ)+1 by omega).trans_le (le_max_right x.2 (3*(s:ℤ)+1)))
  refine ⟨sitePoint (x.1,a),high,r.joined_onWall a (by omega) ?_⟩
  intro z hz h
  have e := r.vertex_eq_right_of_on_wall hs hz (h.trans hx)
  rw [min_eq_left ha,e]
  exact fun H => (not_le_of_gt hy) H.1

theorem right_wall_below (r : RectangleCrossing s) (hs : 0 < s) {x : Site}
    (hx : x.1 = 2*(s:ℤ)) (hy : x.2 < (r.path (Fin.last (r.length+1))).2) :
    sitePoint x ∈ r.lowerPlane := by
  let a := min x.2 (-(3*(s:ℤ))-1)
  have ha : a ≤ x.2 := min_le_left _ _
  have low : (a:ℝ) < -(3*(s:ℝ)) := by
    exact_mod_cast ((min_le_right x.2 (-(3*(s:ℤ))-1)).trans_lt (by omega))
  refine ⟨sitePoint (x.1,a),low,r.joined_onWall a (by omega) ?_⟩
  intro z hz h
  have e := r.vertex_eq_right_of_on_wall hs hz (h.trans hx)
  rw [max_eq_left ha,e]
  exact fun H => (not_le_of_gt hy) H.2

private theorem trace_below_of_left_below (r q : RectangleCrossing s) (hs : 0 < s)
    (disj : Disjoint q.vertices r.vertices) (h : (q.path 0).2 < (r.path 0).2) :
    q.trace ⊆ r.lowerPlane := by
  have dTrace := traceDisjoint_of_vertices q r disj
  have seed : sitePoint (q.path 0) ∈ r.lowerPlane := r.left_wall_below hs q.left h
  have below (x : Site) (hx : x ∈ q.vertices) : sitePoint x ∈ r.lowerPlane := by
    have p := q.vertices_connected ⟨0,rfl⟩ hx
    have hB (z : Site) (hz : z ∈ q.vertices) : sitePoint z ∈ exteriorBand s :=
      q.trace_subset_exteriorBand ((q.sitePoint_mem_trace_iff_vertices z).mpr hz)
    exact r.mem_lowerPlane_of_joinedIn (r.joinedIn_of_disjoint_walk hB disj p).symm seed
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  have vLo := below (q.path i.castSucc) ⟨i.castSucc,rfl⟩
  have zOff : z ∉ r.trace := fun ht => Set.disjoint_left.mp dTrace hz ht
  have hj := r.joinedIn_offTrace_of_edgeImage (q.edge i) (r.lowerPlane_subset vLo).1
    (sitePoint_mem_band_of_mem_rectangle (q.inside i.succ)) (sitePoint_left_mem_edgeImage _ _) hi (r.lowerPlane_subset vLo).2 zOff
  exact r.mem_lowerPlane_of_joinedIn hj.symm vLo

theorem onBoardLowest_unique_trace (hs : 0 < s) {D : Set Site} {r q : RectangleCrossing s}
    {ω : Config} (hr : ω ∈ r.onBoardLowest D) (hq : ω ∈ q.onBoardLowest D) :
    r.trace = q.trace := by
  by_contra ne
  have side := sides hs
  have hd := r.disjoint_vertices_of_distinct_trace_representatives hs side
    (of_onBoardLowest hr) (of_onBoardLowest hq) ne
  have unequal : (r.path 0).2 ≠ (q.path 0).2 := by
    intro h
    have hex : r.path 0 = q.path 0 := Prod.ext (r.left.trans q.left.symm) h
    exact Set.disjoint_left.mp hd (show r.path 0 ∈ r.vertices from ⟨0,rfl⟩)
      (show r.path 0 ∈ q.vertices from ⟨0,hex.symm⟩)
  rcases lt_or_gt_of_ne unequal with h|h
  · have hb := trace_below_of_left_below q r hs hd h
    exact hq.2.2 ⟨r,hr.1,ne,fun z hz hU => Set.disjoint_left.mp (side q).2.2 hU (hb hz),hr.2.1⟩
  · have hb := trace_below_of_left_below r q hs hd.symm h
    exact hr.2.2 ⟨q,hq.1,Ne.symm ne,fun z hz hU => Set.disjoint_left.mp (side r).2.2 hU (hb hz),hq.2.1⟩

theorem onBoardLowest_congr_trace {r q : RectangleCrossing s} (h : r.trace = q.trace) (D : Set Site) :
    r.onBoardLowest D = q.onBoardLowest D := by
  have hv := r.vertices_eq_of_trace_eq h
  have hu : r.upperPlane = q.upperPlane := by unfold upperPlane; rw [h]
  ext ω
  simp only [onBoardLowest,mem_ofPred_eq,allOpen,hv,hu,h]

theorem onBoardLowest_partition (hs : 0 < s) (D : Set Site) :
    (⋃ T : CrossingTrace s, (canonicalCrossing T).onBoardLowest D) =
      {ω | ∃ g : RectangleCrossing s, g.vertices ⊆ D ∧ g.allOpen ω} := by
  ext ω
  rw [mem_iUnion]
  constructor
  · rintro ⟨T,h⟩
    exact ⟨canonicalCrossing T,h.1,h.2.1⟩
  · rintro ⟨r,hr,ho⟩
    obtain ⟨g,hg⟩ := exists_onBoardLowest hs hr ho
    let T : CrossingTrace s := ⟨g.trace,⟨g,rfl⟩⟩
    exact ⟨T,(onBoardLowest_congr_trace (trace_canonicalCrossing T) D).symm ▸ hg⟩

theorem onBoardLowest_pairwiseDisjoint (hs : 0 < s) (D : Set Site) :
    Pairwise (fun T T' : CrossingTrace s => Disjoint ((canonicalCrossing T).onBoardLowest D)
      ((canonicalCrossing T').onBoardLowest D)) := by
  intro T T' hn
  apply Set.disjoint_left.mpr
  intro ω h h'
  apply hn
  exact Subtype.ext (by simpa only [trace_canonicalCrossing] using onBoardLowest_unique_trace hs h h')

#print axioms onBoardLowest_local
#print axioms onBoardLowest_partition
#print axioms onBoardLowest_pairwiseDisjoint

end
end KiwiLean.R404.Triangular.RectangleCrossing

