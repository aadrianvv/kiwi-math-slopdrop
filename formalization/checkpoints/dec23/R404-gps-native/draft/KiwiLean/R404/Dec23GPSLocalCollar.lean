import KiwiLean.R404.Dec23GPSAlmostCrossing

/-! Crop an arbitrary compact continuum between two separated end sets.
Switching colors only in strictly smaller end collars cannot introduce a
full-side tube crossing without producing a genuine almost crossing in the
original coloring. This remains true for wildly nonrectifiable chart sides. -/
noncomputable section
open Real Set TopologicalSpace Filter Metric
open scoped Topology
namespace KiwiLean.R404.GPSQuad
variable {X : Type*} [MetricSpace X]

def tubeCrossed (V : Set X) (r : ℝ) (Q : Quad X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ IsPreconnected K ∧ K ⊆ thickening r (rectangle Q) ∩ V ∧
    (K ∩ side Q false).Nonempty ∧ (K ∩ side Q true).Nonempty

def collar (Q : Quad X) (r : ℝ) := thickening (r/2) (side Q false) ∪ thickening (r/2) (side Q true)

theorem side_radii (q : Quad X) : ∃ r>0, Disjoint (thickening r (side q false)) (thickening r (side q true)) := by
  have HC (b) : IsCompact (side q b) := coe_sideK q b ▸ (sideK q b).isCompact
  have D : Disjoint (side q false) (side q true) := by
    refine disjoint_left.mpr fun x l r => q.left_lt_right.ne ?_
    exact l.1.symm.trans r.1
  exact D.exists_thickenings (HC false) (HC true).isClosed

theorem tube_of_crossed {Q : Quad X} {r : ℝ} (pos : 0<r) {V : Set X} (h : crossed V Q) : tubeCrossed V r Q := by
  obtain ⟨K,C,N,sub,l,b⟩ := h
  exact ⟨K,C,N,sub.trans (inter_subset_inter (self_subset_thickening pos _) Subset.rfl),l,b⟩

theorem tube_trim {Q : Quad X} {r : ℝ} (pos : 0<r)
    (dis : Disjoint (thickening r (side Q false)) (thickening r (side Q true)))
    {A B : Set X} (same : A \ collar Q r ⊆ B) (h : tubeCrossed A r Q) : almostCrossed B r Q := by
  obtain ⟨K,C,N,sub,⟨a,ak,al⟩,b,bk,br⟩ := h
  let : CompactSpace K := isCompact_iff_compactSpace.mp C
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp N
  let L := side Q false
  let R := side Q true
  have nL : L.Nonempty := ⟨a,al⟩
  have nR : R.Nonempty := ⟨b,br⟩
  let f (z : K) := min (infDist z.val L) r-min (infDist z.val R) r
  have F : Continuous f := (((continuous_infDist_pt L).comp continuous_subtype_val).min continuous_const).sub
    (((continuous_infDist_pt R).comp continuous_subtype_val).min continuous_const)
  have ex (p : X) (l : infDist p L < r) : r ≤ infDist p R := le_of_not_gt (fun e =>
    disjoint_left.mp dis ((mem_thickening_iff_infDist_lt nL).mpr l) ((mem_thickening_iff_infDist_lt nR).mpr e))
  have ey (p : X) (l : infDist p R < r) : r ≤ infDist p L := le_of_not_gt (fun e =>
    disjoint_left.mp dis ((mem_thickening_iff_infDist_lt nL).mpr e) ((mem_thickening_iff_infDist_lt nR).mpr l))
  have endsL : f ⟨a,ak⟩ ≤ -(r/2) := by
    have d : infDist a L=0 := infDist_zero_of_mem al
    simp only [f,d,min_eq_left pos.le,min_eq_right (ex a (d ▸ pos))]
    linarith
  have endsR : r/2 ≤ f ⟨b,bk⟩ := by
    have d : infDist b R=0 := infDist_zero_of_mem br
    simp only [f,d,min_eq_left pos.le,min_eq_right (ey b (d ▸ pos))]
    linarith
  obtain ⟨H,HC,HN,band,⟨l,hl,eql⟩,v,hv,eqr⟩ := GPSContinuum.strip_component F
    (show -(r/2)<r/2 by linarith only [pos]) ⟨_,endsL⟩ ⟨_,endsR⟩
  have outside {z : K} (hz : z∈H) : z.val ∉ collar Q r := by
    rcases band hz with ⟨lb,ub⟩
    change -(r/2)≤f z at lb
    change f z≤r/2 at ub
    rintro (a'|b')
    · have h' := (mem_thickening_iff_infDist_lt nL).mp a'
      have lt' : infDist z.val L < r := h'.trans (half_lt_self pos)
      simp only [f,min_eq_left lt'.le,min_eq_right (ex z.val lt')] at lb
      linarith only [lb,h']
    · have h' := (mem_thickening_iff_infDist_lt nR).mp b'
      have lt' : infDist z.val R < r := h'.trans (half_lt_self pos)
      simp only [f,min_eq_left lt'.le,min_eq_right (ey z.val lt')] at ub
      linarith only [ub,h']
  refine ⟨Subtype.val '' H,HC.image continuous_subtype_val,HN.isPreconnected.image _ continuous_subtype_val.continuousOn,
    ?_,⟨l.val,mem_image_of_mem _ hl,?_⟩,v.val,mem_image_of_mem _ hv,?_⟩
  · rintro _ ⟨z,hz,rfl⟩; exact ⟨(sub z.prop).1,same ⟨(sub z.prop).2,outside hz⟩⟩
  · apply (mem_thickening_iff_infDist_lt nL).mpr
    by_contra! h'
    simp only [f,min_eq_right h'] at eql
    linarith only [min_le_right (infDist l.val R) r,eql,pos]
  · apply (mem_thickening_iff_infDist_lt nR).mpr
    by_contra! h'
    simp only [f,min_eq_right h'] at eqr
    linarith only [min_le_right (infDist v.val L) r,eqr,pos]

#print axioms tube_trim
end KiwiLean.R404.GPSQuad
