import KiwiLean.R398.OuterFaceCells
import KiwiLean.R398.OuterFaceNonbridge

/-! The integer winding count agrees on all triangles incident to a
point off the closed walk. It is constant along actual plane paths,
not merely along formal dual edges. In particular every edge of a
biconnected induced triangular graph separates its two local sides. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter
open scoped Classical
noncomputable section

namespace DartLoop

def trace (D : DartLoop) : Set Plane :=
  ⋃ i : Fin D.length, edgeImage (D.vertex i.castSucc) (D.vertex i.succ)

theorem trace_subset_graphTrace {D : DartLoop} {U : Set Site} (h : ∀ i, D.vertex i ∈ U) :
    D.trace ⊆ latticeGraphTrace U := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨⟨(D.vertex i.castSucc,D.vertex i.succ),
    h i.castSucc,h i.succ,D.next i⟩,hi⟩

theorem flux_eq_zero_off_trace {D : DartLoop} {a b : Site} {z : Plane}
    (h : z ∈ edgeImage a b) (no : z ∉ D.trace) : D.flux a b = 0 := by
  unfold flux
  apply Finset.sum_eq_zero
  intro i _
  unfold directedFlux
  have he₁ : ¬ (D.vertex i.castSucc = a ∧ D.vertex i.succ = b) := by
    rintro ⟨h₁,h₂⟩
    exact no (mem_iUnion.mpr ⟨i,by rwa [h₁,h₂]⟩)
  have he₂ : ¬ (D.vertex i.succ = a ∧ D.vertex i.castSucc = b) := by
    rintro ⟨h₁,h₂⟩
    exact no (mem_iUnion.mpr ⟨i,by rwa [h₁,h₂,edgeImage_symm b a]⟩)
  simp [mark,he₁,he₂]

end DartLoop

namespace PlaneCell

theorem winding_eq_of_touch {C D : PlaneCell} {x y : Site} {z : Plane} {L : DartLoop}
    (e : EdgeBetween C D x y) (hz : z ∈ edgeImage x y) (hn : z ∉ L.trace) :
    winding L C = winding L D := by
  have he := DartLoop.flux_eq_zero_off_trace hz hn
  cases e with
  | diagonal a b => simp only [winding]; linarith [L.winding_jump_diagonal a b]
  | vertical a b => simp only [winding]; linarith [L.winding_jump_vertical a b]
  | horizontal a b => simp only [winding]; linarith [L.winding_jump_horizontal a b]

private theorem on_vertical {a b : ℤ} {z : Plane}
    (h₁ : z.1 = a) (h₂ : (b:ℝ) ≤ z.2) (h₃ : z.2 ≤ (b:ℝ)+1) :
    z ∈ edgeImage (a,b) (a,b+1) := by
  refine ⟨z.2-b,⟨by linarith,by linarith⟩,?_⟩
  apply Prod.ext <;> simp [edgePoint,Int.cast_add,h₁]

private theorem on_horizontal {a b : ℤ} {z : Plane}
    (h₁ : z.2 = b) (h₂ : (a:ℝ) ≤ z.1) (h₃ : z.1 ≤ (a:ℝ)+1) :
    z ∈ edgeImage (a,b) (a+1,b) := by
  refine ⟨z.1-a,⟨by linarith,by linarith⟩,?_⟩
  apply Prod.ext <;> simp [edgePoint,Int.cast_add,h₁]

private theorem on_diagonal {a b : ℤ} {z : Plane}
    (h₁ : z.1+z.2 = (a:ℝ)+b+1) (h₂ : (b:ℝ) ≤ z.2) (h₃ : z.2 ≤ (b:ℝ)+1) :
    z ∈ edgeImage (a+1,b) (a,b+1) := by
  refine ⟨z.2-b,⟨by linarith,by linarith⟩,?_⟩
  apply Prod.ext
  · simp [edgePoint,Int.cast_add]
    linarith
  · simp [edgePoint,Int.cast_add]

private theorem start_on_edge (a b : Site) : sitePoint a ∈ edgeImage a b :=
  ⟨0,by norm_num,by simp [edgePoint,sitePoint]⟩

private theorem end_on_edge (a b : Site) : sitePoint b ∈ edgeImage a b :=
  ⟨1,by norm_num,by simp [edgePoint,sitePoint]⟩

private def primary (z : Plane) : PlaneCell :=
  let a := ⌊z.1⌋
  let b := ⌊z.2⌋
  if z.1+z.2 ≤ (a:ℝ)+b+1 then lower a b else upper a b

private theorem ambient_winding_eq_region {L : DartLoop} {C : PlaneCell} {z : Plane}
    (hn : z ∉ L.trace) (hz : z ∈ region C) : winding L (primary z) = winding L C := by
  let a := ⌊z.1⌋
  let b := ⌊z.2⌋
  have ha : (a:ℝ) ≤ z.1 := Int.floor_le _
  have hb : (b:ℝ) ≤ z.2 := Int.floor_le _
  have ha' : z.1 < (a:ℝ)+1 := Int.lt_floor_add_one _
  have hb' : z.2 < (b:ℝ)+1 := Int.lt_floor_add_one _
  have hL (h : z.1+z.2 ≤ (a:ℝ)+b+1) : primary z = lower a b := by simp [primary,a,b,h]
  have hR (h : ¬ z.1+z.2 ≤ (a:ℝ)+b+1) : primary z = upper a b := by simp [primary,a,b,h]
  rcases incident_cases hz ha ha' hb hb' with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · rw [hL h]
  · by_cases hh : z.1+z.2 ≤ (a:ℝ)+b+1
    · rw [hL hh]
      exact winding_eq_of_touch (EdgeBetween.diagonal a b) (on_diagonal (hh.antisymm h) hb hb'.le) hn
    · rw [hR hh]
  · rw [hL (by linarith)]
    exact winding_eq_of_touch (EdgeBetween.vertical a b) (on_vertical h hb hb'.le) hn
  · rw [hL (by linarith)]
    exact winding_eq_of_touch (EdgeBetween.horizontal a b) (on_horizontal h ha ha'.le) hn
  · have hs : z.1+z.2 ≤ (a:ℝ)+b+1 := by rw [h]; simp [sitePoint]
    rw [hL hs]
    have w₁ := winding_eq_of_touch (L := L) (EdgeBetween.vertical a b)
      (h.symm ▸ start_on_edge (a,b) (a,b+1)) hn
    have wz : z ∈ edgeImage (a-1+1,b) (a-1,b+1) := by rw [sub_add_cancel,h]; exact start_on_edge _ _
    have w₂ := winding_eq_of_touch (L := L) (EdgeBetween.diagonal (a-1) b) wz hn
    exact w₁.trans w₂.symm
  · have hs : z.1+z.2 ≤ (a:ℝ)+b+1 := by rw [h]; simp [sitePoint]
    rw [hL hs]
    have w₁ := winding_eq_of_touch (L := L) (EdgeBetween.horizontal a b)
      (h.symm ▸ start_on_edge (a,b) (a+1,b)) hn
    have wz : z ∈ edgeImage (a+1,b-1) (a,b-1+1) := by rw [sub_add_cancel,h]; exact end_on_edge _ _
    have w₂ := winding_eq_of_touch (L := L) (EdgeBetween.diagonal a (b-1)) wz hn
    exact w₁.trans w₂.symm
  · have hs : z.1+z.2 ≤ (a:ℝ)+b+1 := by rw [h]; simp [sitePoint]
    rw [hL hs]
    have w₁ := winding_eq_of_touch (L := L) (EdgeBetween.horizontal a b)
      (h.symm ▸ start_on_edge (a,b) (a+1,b)) hn
    have wz : z ∈ edgeImage (a+1,b-1) (a,b-1+1) := by rw [sub_add_cancel,h]; exact end_on_edge _ _
    have w₂ := winding_eq_of_touch (L := L) (EdgeBetween.diagonal a (b-1)) wz hn
    have wz' : z ∈ edgeImage (a,b-1) (a,b-1+1) := by rw [sub_add_cancel,h]; exact end_on_edge _ _
    have w₃ := winding_eq_of_touch (L := L) (EdgeBetween.vertical a (b-1)) wz' hn
    exact w₁.trans (w₂.symm.trans w₃)

private theorem primary_region (z : Plane) : z ∈ region (primary z) := by
  unfold primary
  dsimp only
  split_ifs with h
  · exact ⟨Int.floor_le _,Int.floor_le _,h⟩
  · exact ⟨(Int.lt_floor_add_one _).le,(Int.lt_floor_add_one _).le,(lt_of_not_ge h).le⟩

def planarWinding (L : DartLoop) (z : Plane) : ℤ := winding L (primary z)

theorem planarWinding_eq_on_cell {L : DartLoop} {C : PlaneCell} {z : Plane}
    (hn : z ∉ L.trace) (hz : z ∈ region C) :
    planarWinding L z = winding L C := ambient_winding_eq_region hn hz

theorem planarWinding_eventuallyEq {L : DartLoop} {z : Plane} (hn : z ∉ L.trace) :
    ∀ᶠ w in nhds z, planarWinding L w = planarWinding L z := by
  filter_upwards [eventually_incident z] with w hw
  exact (planarWinding_eq_on_cell hn (hw (primary w) (primary_region w))).symm

theorem planarWinding_eq_of_joined {L : DartLoop} {z w : Plane}
    (h : JoinedIn L.traceᶜ z w) : planarWinding L z = planarWinding L w := by
  let f := h.somePath
  have hloc : IsLocallyConstant (fun t => planarWinding L (f t)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    exact f.continuous.continuousAt (planarWinding_eventuallyEq (h.somePath_mem t))
  have hs : (Set.range (fun t => planarWinding L (f t))).Subsingleton :=
    (isConnected_range hloc.continuous).isPreconnected.subsingleton
  exact hs ⟨0,congrArg (planarWinding L) f.source⟩ ⟨1,congrArg (planarWinding L) f.target⟩

/-- Two closed triangular cells on opposite sides of any present
edge of a biconnected induced triangular plane graph belong to
different plane components, for points off the actual trace. -/
theorem not_joined_across_biconnected_edge {U : Set Site} (hU : ConnectedAfterDeletion U)
    (large : 3 ≤ U.ncard) {C D : PlaneCell} {a b : Site} (e : EdgeBetween C D a b)
    (ha : a ∈ U) (hb : b ∈ U) {z w : Plane} (hz : z ∈ region C) (hw : w ∈ region D) :
    ¬ JoinedIn (latticeGraphTrace U)ᶜ z w := by
  have adj : adjacent a b := by cases e <;> simp [adjacent]; omega
  obtain ⟨L,lv,lflux⟩ := DartLoop.exists_unit_flux hU large ha hb adj
  intro h
  have hj : JoinedIn L.traceᶜ z w := h.mono (compl_subset_compl.mpr (L.trace_subset_graphTrace lv))
  have eq := planarWinding_eq_of_joined hj
  rw [planarWinding_eq_on_cell hj.source_mem hz,planarWinding_eq_on_cell hj.target_mem hw] at eq
  cases e with
  | diagonal a b => simp only [winding] at eq; linarith [L.winding_jump_diagonal a b]
  | vertical a b => simp only [winding] at eq; linarith [L.winding_jump_vertical a b]
  | horizontal a b => simp only [winding] at eq; linarith [L.winding_jump_horizontal a b]

end PlaneCell

end
end KiwiLean.R404.Triangular
