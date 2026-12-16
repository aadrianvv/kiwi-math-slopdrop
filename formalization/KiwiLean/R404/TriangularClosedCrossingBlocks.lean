import KiwiLean.R404.TriangularRepresentativeDisjoint

/-! R404: an actual closed top-bottom lattice crossing blocks any
actual open left-right crossing. The precise measurable events are
exhibited; only the ordinary band crosscut sides theorem is used. -/

noncomputable section

open Set Relation MeasureTheory
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

def openHorizontalCrossing (s : ℕ) : Set Config :=
  {ω | ∃ r : RectangleCrossing s, r.allOpen ω}

def closedVerticalCrossing (s : ℕ) : Set Config :=
  {ω | ∃ x y : Site, x.2 = 3*(s : ℤ) ∧ y.2 = -(3*(s : ℤ)) ∧
    Walk ({z | ω z = false} ∩ attachmentRectangle s) x y}

theorem measurableSet_openHorizontalCrossing (s : ℕ) :
    MeasurableSet (openHorizontalCrossing s) := by
  have he : openHorizontalCrossing s = ⋃ r : RectangleCrossing s, {ω | r.allOpen ω} := by
    ext ω; simp [openHorizontalCrossing]
  rw [he]
  exact MeasurableSet.iUnion fun r => r.measurableSet_allOpen

theorem measurableSet_closedVerticalCrossing (s : ℕ) :
    MeasurableSet (closedVerticalCrossing s) := by
  let V := {p : Site × Site // p.1.2 = 3*(s : ℤ) ∧ p.2.2 = -(3*(s : ℤ))}
  have he : closedVerticalCrossing s =
      ⋃ p : V, {ω : Config | Walk ({z | ω z = false} ∩ attachmentRectangle s) p.val.1 p.val.2} := by
    ext ω
    simp only [closedVerticalCrossing,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨x,y,hx,hy,hw⟩ => ⟨⟨(x,y),hx,hy⟩,hw⟩,
      fun ⟨p,hp⟩ => ⟨p.val.1,p.val.2,p.property.1,p.property.2,hp⟩⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  apply measurableSet_walk
  intro z
  by_cases hz : z ∈ attachmentRectangle s
  · simpa only [mem_inter_iff,hz,and_true,mem_ofPred_eq] using
      (show MeasurableSet {ω : Config | ω z = false} from
        (measurableSet_singleton false).preimage (measurable_pi_apply z))
  · simp [hz]

theorem RectangleCrossing.joinedIn_of_disjoint_walk {s : ℕ} (r : RectangleCrossing s)
    {U : Set Site} (hB : ∀ x ∈ U, sitePoint x ∈ RectangleCrossing.exteriorBand s)
    (hD : Disjoint U r.vertices) {x y : Site} (hw : Walk U x y) :
    JoinedIn (RectangleCrossing.exteriorBand s ∩ r.traceᶜ) (sitePoint x) (sitePoint y) := by
  obtain ⟨hx,h⟩ := hw
  have hT (z : Site) (hz : z ∈ U) : sitePoint z ∉ r.trace :=
    fun ht => Set.disjoint_left.mp hD hz ((r.sitePoint_mem_trace_iff_vertices z).mp ht)
  induction h with
  | refl => exact JoinedIn.refl ⟨hB x hx,hT x hx⟩
  | @tail a b h' he ih =>
    have H : Walk U x a := ⟨hx,h'⟩
    have ha := H.target_mem
    exact ih.trans (r.joinedIn_offTrace_of_edgeImage he.1 (hB a ha) (hB b he.2)
      (RectangleCrossing.sitePoint_left_mem_edgeImage a b)
      (RectangleCrossing.sitePoint_right_mem_edgeImage a b) (hT a ha) (hT b he.2))

theorem openHorizontalCrossing_disjoint_closedVerticalCrossing {s : ℕ}
    (h : RectangleCrossing.CrosscutTwoSides s) :
    Disjoint (openHorizontalCrossing s) (closedVerticalCrossing s) := by
  apply Set.disjoint_left.mpr
  rintro ω ⟨r,hr⟩ ⟨x,y,hx,hy,hw⟩
  let A := RectangleCrossing.exteriorBand s
  let U := {z | ω z = false} ∩ attachmentRectangle s
  have hU : Disjoint U r.vertices := Set.disjoint_left.mpr fun z hz hv =>
    Bool.false_ne_true (hz.1.symm.trans (hr hv))
  have h₀ (z : Site) (hz : z ∈ U) : sitePoint z ∈ A :=
    RectangleCrossing.sitePoint_mem_band_of_mem_rectangle hz.2
  have hMain := r.joinedIn_of_disjoint_walk h₀ hU hw
  let x' : Site := (x.1,x.2+1)
  let y' : Site := (y.1,y.2-1)
  have hX' : sitePoint x' ∈ A := show sitePoint x ∈ A from h₀ x hw.1
  have hY' : sitePoint y' ∈ A := show sitePoint y ∈ A from h₀ y hw.target_mem
  have hxH : 3*(s : ℝ) < (sitePoint x').2 := by
    change 3*(s : ℝ) < ((x.2+1 : ℤ) : ℝ)
    exact_mod_cast (show 3*(s : ℤ) < x.2+1 by omega)
  have hyH : (sitePoint y').2 < -(3*(s : ℝ)) := by
    change ((y.2-1 : ℤ) : ℝ) < -(3*(s : ℝ))
    exact_mod_cast (show y.2-1 < -(3*(s : ℤ)) by omega)
  have hTraceBound : r.trace ⊆ planeBox 0 (3*s) := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have hb (j : Fin (r.length+2)) : r.path j ∈ boxAround 0 (3*s) := by
      change siteRadius (r.path j-0) ≤ 3*s
      rw [sub_zero]
      obtain ⟨⟨hlo,hhi⟩,⟨hvlo,hvhi⟩⟩ := r.inside j
      change max (r.path j).1.natAbs (r.path j).2.natAbs ≤ 3*s
      omega
    exact edgeImage_subset_planeBox (hb i.castSucc) (hb i.succ) hi
  have hxT : sitePoint x' ∉ r.trace := by
    intro ht
    have hh := (hTraceBound ht).2.2
    have hh' : (sitePoint x').2 ≤ 3*(s : ℝ) := by simpa [planeBox] using hh
    exact (not_lt_of_ge hh') hxH
  have hyT : sitePoint y' ∉ r.trace := by
    intro ht
    have hh := (hTraceBound ht).2.1
    have hh' : -(3*(s : ℝ)) ≤ (sitePoint y').2 := by simpa [planeBox] using hh
    exact (not_lt_of_ge hh') hyH
  have hx₀ : sitePoint x ∉ r.trace := fun ht =>
    Set.disjoint_left.mp hU hw.1 ((r.sitePoint_mem_trace_iff_vertices x).mp ht)
  have hy₀ : sitePoint y ∉ r.trace := fun ht =>
    Set.disjoint_left.mp hU hw.target_mem ((r.sitePoint_mem_trace_iff_vertices y).mp ht)
  have hxAdj : adjacent x' x := Or.inr (Or.inl ⟨rfl,by change |x.2-(x.2+1)| = 1; rw [show x.2-(x.2+1) = (-1 : ℤ) by omega]; norm_num⟩)
  have hyAdj : adjacent y y' := Or.inr (Or.inl ⟨rfl,by change |y.2-1-y.2| = 1; rw [show y.2-1-y.2 = (-1 : ℤ) by omega]; norm_num⟩)
  have hX := r.joinedIn_offTrace_of_edgeImage hxAdj hX' (h₀ x hw.1)
    (RectangleCrossing.sitePoint_left_mem_edgeImage x' x)
    (RectangleCrossing.sitePoint_right_mem_edgeImage x' x) hxT hx₀
  have hY := r.joinedIn_offTrace_of_edgeImage hyAdj (h₀ y hw.target_mem) hY'
    (RectangleCrossing.sitePoint_left_mem_edgeImage y y')
    (RectangleCrossing.sitePoint_right_mem_edgeImage y y') hy₀ hyT
  exact Set.disjoint_left.mp (h r).2.2
    (show sitePoint x' ∈ r.upperPlane from ⟨_,hxH,JoinedIn.refl ⟨hX',hxT⟩⟩)
    (show sitePoint x' ∈ r.lowerPlane from ⟨_,hyH,hX.trans (hMain.trans hY)⟩)

theorem measureReal_openHorizontalCrossing_le_one_sub_closed {s : ℕ}
    (h : RectangleCrossing.CrosscutTwoSides s) (p : Set.Icc (0 : ℝ) 1) :
    (siteLaw p).real (openHorizontalCrossing s) ≤ 1 - (siteLaw p).real (closedVerticalCrossing s) := by
  have h' := measureReal_mono (μ := siteLaw p)
    (Set.subset_univ (openHorizontalCrossing s ∪ closedVerticalCrossing s))
  rw [measureReal_union (openHorizontalCrossing_disjoint_closedVerticalCrossing h)
    (measurableSet_closedVerticalCrossing s)] at h'
  simpa only [le_sub_iff_add_le,measureReal_def,measure_univ,ENNReal.toReal_one] using h'

#print axioms openHorizontalCrossing_disjoint_closedVerticalCrossing
#print axioms measureReal_openHorizontalCrossing_le_one_sub_closed

end KiwiLean.R404.Triangular
