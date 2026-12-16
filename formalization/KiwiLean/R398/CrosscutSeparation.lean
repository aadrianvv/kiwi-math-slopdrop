import KiwiLean.R398.CrosscutWalkScan

/-! The two slab components of a strict crosscut are disjoint.
If joined, the compact hypothetical joining path could be avoided
by closing the crosscut with a low rectangular return outside the
slab. The resulting signed integer ray counts at the two probes
are 0 and 1, contradicting invariance along that actual plane path. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter SimpleGraph
open scoped Classical
noncomputable section

namespace RectangleCrossing

open PlaneCell LatticeWalkGraph

private def probeUpper (s : ℕ) : Site := (s,3*(s:ℤ)+1)
private def probeLower (s : ℕ) : Site := (s,-(3*(s:ℤ))-1)

variable {s : ℕ} (r : RectangleCrossing s)

private theorem trace_height_bounds {x : Plane} (h : x ∈ r.trace) :
    -(3*(s:ℝ)) ≤ x.2 ∧ x.2 ≤ 3*(s:ℝ) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨t,ht,rfl⟩ := hi
  let a := r.path i.castSucc
  let b := r.path i.succ
  have ha : -(3*(s:ℝ)) ≤ a.2 ∧ (a.2:ℝ) ≤ 3*(s:ℝ) := by exact_mod_cast (r.inside i.castSucc).2
  have hb : -(3*(s:ℝ)) ≤ b.2 ∧ (b.2:ℝ) ≤ 3*(s:ℝ) := by exact_mod_cast (r.inside i.succ).2
  change -(3*(s:ℝ)) ≤ (a.2:ℝ)+t*((b.2:ℝ)-a.2) ∧ (a.2:ℝ)+t*((b.2:ℝ)-a.2) ≤ 3*(s:ℝ)
  constructor
  · have H := mul_nonneg ht.1 (sub_nonneg.mpr hb.1)
    have G := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.1)
    nlinarith
  · have H := mul_nonneg ht.1 (sub_nonneg.mpr hb.2)
    have G := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2)
    nlinarith

private theorem joined_upper_cap {x : Plane} (hx : x ∈ exteriorBand s) (h : 3*(s:ℝ)<x.2) :
    JoinedIn (exteriorBand s ∩ r.traceᶜ) x (sitePoint (probeUpper s)) := by
  let S : Set Plane := Icc (s:ℝ) (2*(s:ℝ)) ×ˢ Ioi (3*(s:ℝ))
  have hc : Convex ℝ S := (convex_Icc _ _).prod (convex_Ioi _)
  have he : x ∈ S := ⟨hx,h⟩
  have hf : sitePoint (probeUpper s) ∈ S := by
    have hs0 : 0 ≤ (s:ℝ) := by positivity
    simp [S,probeUpper,sitePoint]
    linarith
  exact ((hc.isPathConnected ⟨x,he⟩).joinedIn x he _ hf).mono
    (fun p hp => ⟨hp.1,fun h => hp.2.not_ge (r.trace_height_bounds h).2⟩)

private theorem joined_lower_cap {x : Plane} (hx : x ∈ exteriorBand s) (h : x.2< -(3*(s:ℝ))) :
    JoinedIn (exteriorBand s ∩ r.traceᶜ) x (sitePoint (probeLower s)) := by
  let S : Set Plane := Icc (s:ℝ) (2*(s:ℝ)) ×ˢ Iio (-(3*(s:ℝ)))
  have hc : Convex ℝ S := (convex_Icc _ _).prod (convex_Iio _)
  have he : x ∈ S := ⟨hx,h⟩
  have hf : sitePoint (probeLower s) ∈ S := by
    have hs0 : 0 ≤ (s:ℝ) := by positivity
    simp [S,probeLower,sitePoint]
    linarith
  exact ((hc.isPathConnected ⟨x,he⟩).joinedIn x he _ hf).mono
    (fun p hp => ⟨hp.1,fun h => hp.2.not_ge (r.trace_height_bounds h).1⟩)

private theorem probe_joined_of_both {x : Plane} (h : x ∈ r.upperPlane ∩ r.lowerPlane) :
    JoinedIn (exteriorBand s ∩ r.traceᶜ) (sitePoint (probeUpper s)) (sitePoint (probeLower s)) := by
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := h
  exact ((r.joined_upper_cap ha'.target_mem.1 ha).symm.trans ha'.symm).trans
    (hb'.trans (r.joined_lower_cap hb'.target_mem.1 hb))

private theorem scan_toWalk_horizontal {a b : Site} (e : latticeWalkGraph.Adj a b)
    (h : a.2=b.2) (x y : ℤ) : scan e.toWalk x y = 0 := by
  have hw : ∀ z ∈ e.toWalk.support, z.2=a.2 := by
    intro z hz
    change z ∈ [a,b] at hz
    simp at hz
    rcases hz with rfl|rfl
    · rfl
    · exact h.symm
  exact scan_of_horizontal e.toWalk hw

/-- An arbitrarily low return below the slab can be chosen without
altering the crosscut trace in the slab anywhere except that
bottom row. Its integer winding at the two probe cells is exact. -/
private theorem low_return_winding {B : ℤ} (hB : B < (probeLower s).2) :
    ∃ L : DartLoop, L.trace ∩ exteriorBand s ⊆ r.trace ∪ {x | x.2=(B:ℝ)} ∧
      L.lowerWinding (probeUpper s).1 (probeUpper s).2 = 0 ∧
      L.lowerWinding (probeLower s).1 (probeLower s).2 = 1 := by
  let a := r.path 0
  let b := r.path (Fin.last (r.length+1))
  let a' : Site := ((s:ℤ)-1,a.2)
  let b' : Site := (2*(s:ℤ)+1,b.2)
  let A : Site := (a'.1,B)
  let G : Site := (b'.1,B)
  have ax : a.1 = (s:ℤ) := r.left
  have bx : b.1 = 2*(s:ℤ) := r.right
  have ay := (r.inside 0).2
  have by' := (r.inside (Fin.last (r.length+1))).2
  change -(3*(s:ℤ)) ≤ a.2 ∧ a.2 ≤ 3*(s:ℤ) at ay
  change -(3*(s:ℤ)) ≤ b.2 ∧ b.2 ≤ 3*(s:ℤ) at by'
  change B < -(3*(s:ℤ))-1 at hB
  have eA : latticeWalkGraph.Adj a' a := by
    change adjacent a' a
    refine Or.inl ⟨?_,rfl⟩
    change |a.1-((s:ℤ)-1)|=1
    rw [ax]; simp
  have eB : latticeWalkGraph.Adj b b' := by
    change adjacent b b'
    refine Or.inl ⟨?_,rfl⟩
    change |2*(s:ℤ)+1-b.1|=1
    rw [bx]; simp
  have hAB : a'.1 ≤ b'.1 := by change (s:ℤ)-1 ≤ 2*(s:ℤ)+1; omega
  have walkL : Walk (({a'.1} : Set ℤ) ×ˢ Icc B a.2) A a' :=
    walk_integer_column (mem_singleton _) ⟨le_rfl,by omega⟩ ⟨by omega,le_rfl⟩
  have walkR : Walk (({b'.1} : Set ℤ) ×ˢ Icc B b.2) b' G :=
    walk_integer_column (mem_singleton _) ⟨by omega,le_rfl⟩ ⟨le_rfl,by omega⟩
  have walkB : Walk (Icc a'.1 b'.1 ×ˢ ({B} : Set ℤ)) G A :=
    walk_integer_row (mem_singleton _) ⟨hAB,le_rfl⟩ ⟨le_rfl,hAB⟩
  obtain ⟨pL,pLmem⟩ := walk_with_support walkL
  obtain ⟨pR,pRmem⟩ := walk_with_support walkR
  obtain ⟨pB,pBmem⟩ := walk_with_support walkB
  let p := (ofCrossing r).append (eB.toWalk.append (pR.append (pB.append (pL.append eA.toWalk))))
  refine ⟨loop p,?_,?_,?_⟩
  · rw [loop_trace]
    unfold p
    rw [trace_append,trace_ofCrossing,trace_append,trace_of_edge,trace_append,trace_append,trace_append,trace_of_edge]
    rintro w ⟨hW,hband⟩
    have h₁ : (s:ℝ) ≤ w.1 := hband.1
    have h₂ : w.1 ≤ 2*(s:ℝ) := hband.2
    rcases hW with h|h|h|h|h|h
    · exact Or.inl h
    · obtain ⟨t,ht,rfl⟩ := h
      have hh : (edgePoint b b' t).1 = 2*(s:ℝ)+t := by
        simp [edgePoint,b',bx]
      rw [hh] at h₂
      have hz : t=0 := by linarith [ht.1]
      rw [hz,edgePoint_zero]
      exact Or.inl ((r.sitePoint_mem_trace_iff_vertices b).mpr ⟨Fin.last (r.length+1),rfl⟩)
    · have hR : LatticeWalkGraph.trace pR ⊆ ({(2*(s:ℝ)+1)} : Set ℝ) ×ˢ (univ : Set ℝ) :=
        trace_subset_convex_of_support pR ((convex_singleton _).prod convex_univ) (fun v hv => by
          have hh : v.1 = 2*(s:ℤ)+1 := (pRmem v hv).1
          refine ⟨?_,mem_univ _⟩
          change (v.1:ℝ)=2*(s:ℝ)+1
          exact_mod_cast hh)
      have hh := (hR h).1
      change w.1 = 2*(s:ℝ)+1 at hh
      exfalso; linarith
    · have hBot : LatticeWalkGraph.trace pB ⊆ (univ : Set ℝ) ×ˢ ({(B:ℝ)} : Set ℝ) :=
        trace_subset_convex_of_support pB (convex_univ.prod (convex_singleton _)) (fun v hv => by
          have hh : v.2 = B := (pBmem v hv).2
          refine ⟨mem_univ _,?_⟩
          change (v.2:ℝ)=B
          exact_mod_cast hh)
      exact Or.inr ((hBot h).2)
    · have hL : LatticeWalkGraph.trace pL ⊆ ({((s:ℝ)-1)} : Set ℝ) ×ˢ (univ : Set ℝ) :=
        trace_subset_convex_of_support pL ((convex_singleton _).prod convex_univ) (fun v hv => by
          have hh : v.1 = (s:ℤ)-1 := (pLmem v hv).1
          refine ⟨?_,mem_univ _⟩
          change (v.1:ℝ)=(s:ℝ)-1
          exact_mod_cast hh)
      have hh := (hL h).1
      change w.1 = (s:ℝ)-1 at hh
      exfalso; linarith
    · obtain ⟨t,ht,rfl⟩ := h
      have hh : (edgePoint a' a t).1 = (s:ℝ)-1+t := by
        simp [edgePoint,a',ax]
      rw [hh] at h₁
      have hz : t=1 := by linarith [ht.2]
      rw [hz,edgePoint_one]
      exact Or.inl ((r.sitePoint_mem_trace_iff_vertices a).mpr ⟨0,rfl⟩)
  · rw [loop_scan]
    change scan p (s:ℤ) (3*(s:ℤ)+1) = 0
    simp only [p,scan_append,scan_toWalk_horizontal eA rfl,scan_toWalk_horizontal eB rfl]
    have hC : scan (ofCrossing r) (s:ℤ) (3*(s:ℤ)+1) = 0 := scan_of_below _ (fun x hx =>
      ((support_ofCrossing r x hx).2.2).trans (by omega))
    have hR : scan pR (s:ℤ) (3*(s:ℤ)+1) = 0 := scan_of_right _ (fun x hx => by
      have hh : x.1 = 2*(s:ℤ)+1 := (pRmem x hx).1
      omega)
    have hBot : scan pB (s:ℤ) (3*(s:ℤ)+1) = 0 := scan_of_horizontal _ (fun x hx => (pBmem x hx).2)
    have hL := scan_of_vertical pL (fun x hx => (pLmem x hx).1) (show (s:ℤ)-1 ≤ s by omega)
      (y := 3*(s:ℤ)+1)
    rw [hC,hR,hBot,hL]
    dsimp only [A,a']
    have hy₀ : ¬ (3*(s:ℤ)+1 < a.2) := by omega
    have hy₁ : ¬ (3*(s:ℤ)+1 < B) := by omega
    simp [DartLoop.mark,hy₀,hy₁]
  · rw [loop_scan]
    change scan p (s:ℤ) (-(3*(s:ℤ))-1) = 1
    simp only [p,scan_append,scan_toWalk_horizontal eA rfl,scan_toWalk_horizontal eB rfl]
    have hC : scan (ofCrossing r) (s:ℤ) (-(3*(s:ℤ))-1) = 0 := scan_of_above _ (fun x hx =>
      (show -(3*(s:ℤ))-1 < -(3*(s:ℤ)) by omega).trans_le (support_ofCrossing r x hx).2.1)
    have hR : scan pR (s:ℤ) (-(3*(s:ℤ))-1) = 0 := scan_of_right _ (fun x hx => by
      have hh : x.1 = 2*(s:ℤ)+1 := (pRmem x hx).1
      omega)
    have hBot : scan pB (s:ℤ) (-(3*(s:ℤ))-1) = 0 := scan_of_horizontal _ (fun x hx => (pBmem x hx).2)
    have hL := scan_of_vertical pL (fun x hx => (pLmem x hx).1) (show (s:ℤ)-1 ≤ s by omega)
      (y := -(3*(s:ℤ))-1)
    rw [hC,hR,hBot,hL]
    dsimp only [A,a']
    have hy₀ : -(3*(s:ℤ))-1 < a.2 := by omega
    have hy₁ : ¬ (-(3*(s:ℤ))-1 < B) := by omega
    simp [DartLoop.mark,hy₀,hy₁]

/-- The actual upper and lower open components of any strict
rectangle crosscut are disjoint in the infinite closed slab. -/
theorem upper_lower_disjoint : Disjoint r.upperPlane r.lowerPlane := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hp := r.probe_joined_of_both ⟨hx,hy⟩
  let f := hp.somePath
  have H := (isCompact_range f.continuous).image continuous_snd
  obtain ⟨M,hM⟩ := H.bddBelow
  let B : ℤ := min (⌊M⌋-1) ((probeLower s).2-1)
  have hB : B < (probeLower s).2 :=
    (min_le_right _ _).trans_lt (by omega)
  have Bm : (B:ℝ) < M := by
    have h₀ : (B:ℝ) ≤ (⌊M⌋:ℝ)-1 := by exact_mod_cast (min_le_left (⌊M⌋-1) ((probeLower s).2-1))
    linarith [Int.floor_le M]
  obtain ⟨L,hL,hup,hlo⟩ := r.low_return_winding hB
  have hf : JoinedIn L.traceᶜ (sitePoint (probeUpper s)) (sitePoint (probeLower s)) := by
    refine ⟨f,fun t => ?_⟩
    intro ht
    have hh := hL ⟨ht,(hp.somePath_mem t).1⟩
    rcases hh with ht'|ht'
    · exact (hp.somePath_mem t).2 ht'
    · have hge : M ≤ (f t).2 := hM ⟨f t,⟨t,rfl⟩,rfl⟩
      change (f t).2 = B at ht'
      linarith
  have hw := planarWinding_eq_of_joined hf
  have inCell (a : Site) : sitePoint a ∈ (PlaneCell.lower a.1 a.2).region := by
    simp [sitePoint,PlaneCell.region]
  rw [planarWinding_eq_on_cell hf.source_mem (inCell _),planarWinding_eq_on_cell hf.target_mem (inCell _)] at hw
  change L.lowerWinding (probeUpper s).1 (probeUpper s).2 =
    L.lowerWinding (probeLower s).1 (probeLower s).2 at hw
  omega

end RectangleCrossing

end
end KiwiLean.R404.Triangular
