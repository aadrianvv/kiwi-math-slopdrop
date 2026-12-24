import KiwiLean.R404.ProjectionCrossing
import KiwiLean.R398.HexSkewBoard

/-! # Putting the four possible long directions into horizontal coordinates

The lattice reflection (x,y) ↦ (x,−x−y) exchanges the y and x+y
projections up to sign. A subsequent axis exchange, if needed, gives
an ordinary horizontal crossing. We retain the bounds on the position
and height of the strip for a finite grid cover.
-/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection

open Set MeasureTheory

private def frame (n : ℕ) : Set Site :=
  {z | 1 ≤ z.1 ∧ z.1 ≤ (n : ℤ)-1 ∧ -21*(n : ℤ) ≤ z.2 ∧ z.2 ≤ 21*(n : ℤ)}

private def pair (n : ℕ) (e : ℤ) : Set Config :=
  gapWalk (frame n) e Prod.fst Prod.snd ∪ gapWalk (frame n) e Prod.snd Prod.fst

private def mirror (ω : Config) := orientConfig false true (reflectSkewConfig 0 ω)

private theorem reflected_site (z : Site) :
    orientSite false true (reflectSkew 0 z) = (z.1,-diagonal z) := by
  apply Prod.ext <;> simp [orientSite,reflectSkew,diagonal]

private theorem reflected_walk {a b : Site} {ω : Config} {n : ℕ} {S T : Set Site}
    (P : Walk ((openSites ω ∩ strictBox 0 0 n (20*n)) ∩ S) a b)
    (st : ∀ z ∈ S, (z.1,-diagonal z) ∈ T) :
    Walk ((openSites (mirror ω) ∩ frame n) ∩ T) (a.1,-diagonal a) (b.1,-diagonal b) := by
  rw [← reflected_site,← reflected_site]
  apply (P.reflectSkew_of_mapsTo 0 (mapsTo_image _ _)).orient_of_mapsTo false true
  rintro _ ⟨z,⟨⟨color,xl,xh,yl,yh⟩,s⟩,rfl⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · change ω (reflectSkew 0 (orientSite false true
      (orientSite false true (reflectSkew 0 z)))) = true
    rw [orientSite_involutive,reflectSkew_involutive]
    exact color
  · rw [reflected_site]
    change 1 ≤ z.1 ∧ z.1 ≤ (n : ℤ)-1 ∧
      -21*(n : ℤ) ≤ -diagonal z ∧ -diagonal z ≤ 21*(n : ℤ)
    unfold diagonal
    omega
  · rw [reflected_site]
    exact st z s

private theorem diagonal_pair (n : ℕ) (e : ℤ) :
    tilted (strictBox 0 0 n (20*n)) e ⊆ pair n e ∪ mirror ⁻¹' pair n e := by
  have sub : strictBox 0 0 n (20*n) ⊆ frame n := by
    rintro z ⟨xl,xh,yl,yh⟩
    change 1 ≤ z.1 ∧ z.1 ≤ (n : ℤ)-1 ∧ -21*(n : ℤ) ≤ z.2 ∧ z.2 ≤ 21*(n : ℤ)
    omega
  rintro ω ((⟨a,b,l,h,lh,dist,P⟩ | ⟨a,b,l,h,lh,dist,P⟩) |
    (⟨a,b,l,h,lh,dist,P⟩ | ⟨a,b,l,h,lh,dist,P⟩))
  · exact Or.inl (Or.inl ⟨a,b,l,h,lh,dist,P.mono
      (inter_subset_inter (inter_subset_inter Subset.rfl sub) Subset.rfl)⟩)
  · exact Or.inl (Or.inr ⟨a,b,l,h,lh,dist,P.mono
      (inter_subset_inter (inter_subset_inter Subset.rfl sub) Subset.rfl)⟩)
  · refine Or.inr (Or.inl ⟨(a.1,-diagonal a),(b.1,-diagonal b),-h,-l,
      by omega,?_,reflected_walk P ?_⟩)
    · change -l - -h + e < |b.1 - a.1|
      omega
    · rintro z ⟨lo,hi⟩
      change -h ≤ -diagonal z ∧ -diagonal z ≤ -l
      omega
  · refine Or.inr (Or.inr ⟨(a.1,-diagonal a),(b.1,-diagonal b),l,h,
      lh,?_,reflected_walk P (fun z hz => hz)⟩)
    change h - l + e < |(-diagonal b) - -diagonal a|
    rw [show -diagonal b - -diagonal a = -(diagonal b - diagonal a) by omega, abs_neg]
    exact dist

/-- In the first case there is room to round the height upwards.
In the second the containing vertical interval is already fixed. -/
def aligned (n : ℕ) (e : ℤ) : Set Config :=
  {ω | ∃ (a b : Site) (l h : ℤ),
    -22*(n : ℤ) ≤ a.1 ∧ a.1 ≤ 22*(n : ℤ) ∧ -22*(n : ℤ) ≤ l ∧ l ≤ 22*(n : ℤ) ∧
    l ≤ h ∧ (h - l + e ≤ (n : ℤ)-2 ∨ (1 ≤ l ∧ h ≤ (n : ℤ)-1)) ∧
    h - l + e < b.1 - a.1 ∧ Walk (openSites ω ∩ {z | l ≤ z.2 ∧ z.2 ≤ h}) a b}

private theorem align {a b : Site} {ω : Config} {n : ℕ} {e l h : ℤ}
    (ax : -22*(n : ℤ) ≤ a.1 ∧ a.1 ≤ 22*(n : ℤ))
    (bx : -22*(n : ℤ) ≤ b.1 ∧ b.1 ≤ 22*(n : ℤ))
    (ll : -22*(n : ℤ) ≤ l ∧ l ≤ 22*(n : ℤ)) (lh : l ≤ h)
    (band : h - l + e ≤ (n : ℤ)-2 ∨ (1 ≤ l ∧ h ≤ (n : ℤ)-1))
    (dist : h - l + e < |b.1 - a.1|)
    (P : Walk (openSites ω ∩ {z | l ≤ z.2 ∧ z.2 ≤ h}) a b) : ω ∈ aligned n e := by
  rcases le_total a.1 b.1 with h|h
  · rw [abs_of_nonneg (by omega)] at dist
    exact ⟨a,b,l,_,ax.1,ax.2,ll.1,ll.2,lh,band,dist,P⟩
  · rw [abs_of_nonpos (by omega)] at dist
    exact ⟨b,a,l,_,bx.1,bx.2,ll.1,ll.2,lh,band,by omega,P.symm⟩

private theorem pair_aligned (n : ℕ) {e : ℤ} (ep : 0 ≤ e) :
    pair n e ⊆ aligned n e ∪ orientConfig true false ⁻¹' aligned n e := by
  rintro ω (⟨a,b,l,h,lh,dist,P⟩ | ⟨a,b,l,h,lh,dist,P⟩)
  · have A := P.1.1.2
    have B := P.target_mem.1.2
    have H := P.1.2
    change l ≤ a.2 ∧ a.2 ≤ h at H
    simp only [frame,mem_ofPred_eq] at A B
    have width : |b.1 - a.1| ≤ (n : ℤ)-2 := abs_le.mpr (by omega)
    refine Or.inl (align (by omega) (by omega) (by omega) lh (Or.inl (by omega)) dist ?_)
    apply P.mono
    exact fun _ hz => ⟨hz.1.1,hz.2⟩
  · have A := P.1.1.2
    have B := P.target_mem.1.2
    have H := P.1.2
    change l ≤ a.1 ∧ a.1 ≤ h at H
    simp only [frame,mem_ofPred_eq] at A B
    right
    refine align (ω := orientConfig true false ω)
      (a := orientSite true false a) (b := orientSite true false b)
      (l := max 1 l) (h := min ((n : ℤ)-1) h) ?_ ?_ (by omega) (by omega)
      (Or.inr (by omega)) ?_ (P.orient_of_mapsTo true false ?_)
    · change -22*(n : ℤ) ≤ a.2 ∧ a.2 ≤ 22*(n : ℤ)
      omega
    · change -22*(n : ℤ) ≤ b.2 ∧ b.2 ≤ 22*(n : ℤ)
      omega
    · change min ((n : ℤ)-1) h - max 1 l + e < |b.2 - a.2|
      omega
    · rintro z ⟨⟨color,box⟩,lo,hi⟩
      refine ⟨?_,?_,?_⟩
      · change ω (orientSite true false (orientSite true false z)) = true
        rw [orientSite_involutive]
        exact color
      · exact max_le box.1 lo
      · exact le_min box.2.1 hi

private theorem union_action {μ : Measure Config} [IsProbabilityMeasure μ]
    {E A : Set Config} {f : Config → Config} (pres : MeasurePreserving f μ μ)
    (sub : E ⊆ A ∪ f ⁻¹' A) : μ.real E ≤ 2 * μ.real A := by
  have pre : μ.real (f ⁻¹' A) ≤ μ.real A := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    have h := Measure.le_map_apply (μ := μ) pres.measurable.aemeasurable A
    rwa [pres.map_eq] at h
  rw [two_mul]
  exact ((measureReal_mono sub).trans (measureReal_union_le _ _)).trans (add_le_add le_rfl pre)

theorem tilted_le_aligned (p : Set.Icc (0 : ℝ) 1) (n : ℕ) {e : ℤ} (ep : 0 ≤ e) :
    (siteLaw p).real (tilted (strictBox 0 0 n (20*n)) e) ≤
      4 * (siteLaw p).real (aligned n e) := by
  have pres : MeasurePreserving mirror (siteLaw p) (siteLaw p) :=
    (measurePreserving_orientConfig false true p).comp (measurePreserving_reflectSkewConfig 0 p)
  have h := union_action pres (diagonal_pair n e)
  have k := union_action (measurePreserving_orientConfig true false p) (pair_aligned n ep)
  linarith only [h,k]

#print axioms tilted_le_aligned

end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection
