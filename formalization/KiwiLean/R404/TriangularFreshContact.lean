import KiwiLean.R404.TriangularAttachmentStrips
import Mathlib.Topology.Connected.PathConnected

/-! R404: paths from a fresh upper box to the deterministic crossing
can be stopped at first contact. The prefix uses only sites in the
upper component of its own wide strip, with a final step to a
known crossing vertex; mid-edge contacts cannot occur. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

def widePlaneStrip (t : ℕ) (column : ℤ) : Set Plane :=
  {z | |z.1-(column : ℝ)| ≤ 20*(t : ℝ)}

theorem sitePoint_mem_widePlaneStrip {t : ℕ} {column : ℤ} {x : Site} :
    sitePoint x ∈ widePlaneStrip t column ↔ x ∈ wideStrip t column := by
  change |(x.1 : ℝ)-(column : ℝ)| ≤ 20*(t : ℝ) ↔ |x.1-column| ≤ 20*(t : ℤ)
  exact_mod_cast Iff.rfl

theorem edgeImage_subset_widePlaneStrip {t : ℕ} {column : ℤ} {a b : Site}
    (ha : a ∈ wideStrip t column) (hb : b ∈ wideStrip t column) :
    edgeImage a b ⊆ widePlaneStrip t column := by
  rintro z ⟨q,hq,rfl⟩
  have ha' : |(a.1 : ℝ)-(column : ℝ)| ≤ 20*(t : ℝ) := sitePoint_mem_widePlaneStrip.mpr ha
  have hb' : |(b.1 : ℝ)-(column : ℝ)| ≤ 20*(t : ℝ) := sitePoint_mem_widePlaneStrip.mpr hb
  have he : (edgePoint a b q).1-(column : ℝ) =
      (1-q)*((a.1 : ℝ)-column) + q*((b.1 : ℝ)-column) := by simp only [edgePoint]; ring
  change |(edgePoint a b q).1-(column : ℝ)| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq.2),abs_of_nonneg hq.1]
  calc
    _ ≤ (1-q)*(20*(t : ℝ)) + q*(20*(t : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hq.2))
        (mul_le_mul_of_nonneg_left hb' hq.1)
    _ = _ := by ring

/-- Only geometric, not color-dependent, definition of the fresh
upper component of the clipped strip. -/
def aboveCrossing {n : ℕ} (u : Fin (n+1) → Site) (t : ℕ) (column : ℤ) (top : ℝ) : Set Site :=
  {x | ∃ z : Plane, top < z.2 ∧
    JoinedIn (widePlaneStrip t column ∩ (finitePathTrace u)ᶜ) (sitePoint x) z}

theorem mem_aboveCrossing_strip {n : ℕ} {u : Fin (n+1) → Site} {t : ℕ} {column : ℤ}
    {top : ℝ} {x : Site} (hx : x ∈ aboveCrossing u t column top) :
    x ∈ wideStrip t column := by
  obtain ⟨_,_,h⟩ := hx
  exact sitePoint_mem_widePlaneStrip.mp h.source_mem.1

theorem pathVertex_mem_finitePathTrace {n : ℕ} (hn : 0 < n) (u : Fin (n+1) → Site)
    {x : Site} (hx : x ∈ Set.range u) :
    sitePoint x ∈ finitePathTrace u := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨i,rfl⟩ := hx
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact mem_iUnion.mpr ⟨Fin.last n,⟨1,by norm_num,by
        apply Prod.ext <;> simp [Fin.succ_last,edgePoint,sitePoint]⟩⟩
    · exact mem_iUnion.mpr ⟨j,⟨0,by norm_num,by simp [edgePoint,sitePoint]⟩⟩

theorem adjacent_leave_aboveCrossing_hits_vertex {n : ℕ} (hn : 0 < n) {u : Fin (n+1) → Site}
    (hu : ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ)) {t : ℕ} {column : ℤ} {top : ℝ}
    {x y : Site} (hx : x ∈ aboveCrossing u t column top) (hy : y ∈ wideStrip t column)
    (hxy : adjacent x y) (hnAbove : y ∉ aboveCrossing u t column top) :
    y ∈ Set.range u := by
  have hxstrip := mem_aboveCrossing_strip hx
  obtain ⟨z,hz,habove⟩ := hx
  have hxNo : x ∉ Set.range u :=
    fun h => habove.source_mem.2 (pathVertex_mem_finitePathTrace hn u h)
  by_contra hyNo
  have hEdge : edgeImage x y ⊆ widePlaneStrip t column ∩ (finitePathTrace u)ᶜ := by
    intro w hw
    refine ⟨edgeImage_subset_widePlaneStrip hxstrip hy hw,?_⟩
    intro hw'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw'
    obtain ⟨v,hv,hv'⟩ := adjacent_edge_images_nonempty_implies_common_site
      hxy (hu i) ⟨w,hw,hi⟩
    have hvr : v ∈ Set.range u := by
      simp only [mem_insert_iff,mem_singleton_iff] at hv'
      rcases hv' with h | h
      · exact ⟨i.castSucc,h.symm⟩
      · exact ⟨i.succ,h.symm⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hxNo hvr
    · exact hyNo hvr
  have hl : JoinedIn (widePlaneStrip t column ∩ (finitePathTrace u)ᶜ) (sitePoint x) (sitePoint y) := by
    have hc : Continuous (edgePoint x y) := by unfold edgePoint; fun_prop
    apply JoinedIn.ofLine hc.continuousOn
    · simp [edgePoint,sitePoint]
    · apply Prod.ext <;> simp [edgePoint,sitePoint]
    · rintro w ⟨q,hq,rfl⟩
      exact hEdge ⟨q,hq,rfl⟩
  exact hnAbove ⟨z,hz,hl.symm.trans habove⟩

/-- Stop an actual strip path at first contact with the crossing.
The whole prefix is in the fresh upper component. This is the
deterministic transfer behind the fresh-upper-sites trial. -/
theorem first_contact_from_above {n : ℕ} (hn : 0 < n) {u : Fin (n+1) → Site}
    (hu : ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ)) {t : ℕ} {column : ℤ} {top : ℝ}
    {U : Set Site} (hU : U ⊆ wideStrip t column)
    {a b : Site} (ha : a ∈ aboveCrossing u t column top) (hb : b ∈ Set.range u)
    (hwalk : Walk U a b) :
    ∃ x y, Walk (U ∩ aboveCrossing u t column top) a x ∧ adjacent x y ∧
      y ∈ U ∧ y ∈ Set.range u := by
  rcases hwalk.stay_or_first_exit ha with hw | ⟨x,y,hx,hxy,hy,hy'⟩
  · obtain ⟨_,_,habove⟩ := hw.target_mem.2
    exact (habove.source_mem.2 (pathVertex_mem_finitePathTrace hn u hb)).elim
  · exact ⟨x,y,hx,hxy,hy,adjacent_leave_aboveCrossing_hits_vertex hn hu
      hx.target_mem.2 (hU hy) hxy hy'⟩

/-- Any eligible box whose upward rays miss the crossing lies in the
actual upper connected region of its own wide strip. -/
theorem box_subset_aboveCrossing_of_upward_clear {n : ℕ} (u : Fin (n+1) → Site)
    (t : ℕ) (center : Site) (top : ℝ)
    (hclear : ∀ P : Plane, |P.1-(center.1 : ℝ)| ≤ t →
      (center.2 : ℝ)-t ≤ P.2 → P ∉ finitePathTrace u) :
    boxAround center t ⊆ aboveCrossing u t center.1 top := by
  intro x hx
  rw [boxAround_eq_prod] at hx
  have hxlo : (center.1 : ℝ)-(t : ℝ) ≤ x.1 := by exact_mod_cast hx.1.1
  have hxhi : (x.1 : ℝ) ≤ (center.1 : ℝ)+(t : ℝ) := by exact_mod_cast hx.1.2
  have hx₁ : |(x.1 : ℝ)-(center.1 : ℝ)| ≤ t := abs_le.mpr ⟨by linarith,by linarith⟩
  have hx₂ : (center.2 : ℝ)-t ≤ x.2 := by exact_mod_cast hx.2.1
  let L : ℝ := max (x.2 : ℝ) (top+1)
  let f (q : ℝ) : Plane := (x.1, (x.2 : ℝ)+q*(L-(x.2 : ℝ)))
  have hL : (x.2 : ℝ) ≤ L := le_max_left _ _
  have hTop : top < L := (by linarith : top < top+1).trans_le (le_max_right _ _)
  refine ⟨((x.1 : ℝ),L),hTop,JoinedIn.ofLine (f := f) ?_ ?_ ?_ ?_⟩
  · have hc : Continuous f := by unfold f; fun_prop
    exact hc.continuousOn
  · simp [f,sitePoint]
  · simp [f]
  · rintro z ⟨q,hq,rfl⟩
    have hq₀ : 0 ≤ q := hq.1
    have hheight : (center.2 : ℝ)-t ≤ (f q).2 := hx₂.trans
      (le_add_of_nonneg_right (mul_nonneg hq₀ (sub_nonneg.mpr hL)))
    exact ⟨hx₁.trans (by have ht₀ := Nat.cast_nonneg (α := ℝ) t; linarith),
      hclear _ hx₁ hheight⟩

#print axioms first_contact_from_above
#print axioms box_subset_aboveCrossing_of_upward_clear

end KiwiLean.R404.Triangular
