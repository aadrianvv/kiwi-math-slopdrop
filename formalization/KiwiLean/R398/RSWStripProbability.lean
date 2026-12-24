import KiwiLean.R398.RSWStripGeometry
import KiwiLean.R398.WiredWindowProbability

/-! The wide crossing in the mesoscopic window follows from the
existing fixed-aspect attachment crossing. Horizontally glue 201
copies using 200 transverse squares; all site events are increasing
finite cylinders under the very same critical product law. -/

namespace KiwiLean.R398.Arm

open Set MeasureTheory
open KiwiLean.R404.Triangular
open scoped Classical ENNReal
noncomputable section

private theorem open_of_le {ω ν : Config} (h : ω ≤ ν) : openSites ω ⊆ openSites ν := by
  intro z hz
  have hh : ω z ≤ ν z := h z
  change ω z = true at hz
  change ν z = true
  rw [hz] at hh
  cases hν : ν z
  · rw [hν] at hh
    exact False.elim ((by decide : ¬ true ≤ false) hh)
  · rfl

theorem upper_horizontalRect (x y : ℤ) (w h : ℕ) : IsUpperSet (horizontalRect x y w h) := by
  rintro ω ν hh ⟨l,r,hl,hr,p⟩
  exact ⟨l,r,hl,hr,p.mono (inter_subset_inter_left _ (open_of_le hh))⟩

theorem upper_verticalRect (x y : ℤ) (w h : ℕ) : IsUpperSet (verticalRect x y w h) := by
  rintro ω ν hh ⟨b,t,hb,ht,p⟩
  exact ⟨b,t,hb,ht,p.mono (inter_subset_inter_left _ (open_of_le hh))⟩

private theorem rect_opens_congr {S : Set Site} {ω ν : Config}
    (same : ∀ z ∈ S, ω z = ν z) : openSites ω ∩ S = openSites ν ∩ S := by
  ext z
  exact ⟨fun hz => ⟨(same z hz.2).symm.trans hz.1,hz.2⟩,
    fun hz => ⟨(same z hz.2).trans hz.1,hz.2⟩⟩

theorem local_horizontalRect (x y : ℤ) (w h : ℕ) :
    SiteLocal (axisRectangle x y w h) (horizontalRect x y w h) := by
  intro ω ν he
  change (∃ l r : Site, l.1=x ∧ r.1=x+(w:ℤ) ∧ Walk (openSites ω ∩ axisRectangle x y w h) l r) ↔ _
  rw [rect_opens_congr he]
  rfl

theorem local_verticalRect (x y : ℤ) (w h : ℕ) :
    SiteLocal (axisRectangle x y w h) (verticalRect x y w h) := by
  intro ω ν he
  change (∃ b t : Site, b.2=y ∧ t.2=y+(h:ℤ) ∧ Walk (openSites ω ∩ axisRectangle x y w h) b t) ↔ _
  rw [rect_opens_congr he]
  rfl

private theorem shift_walk {x y : ℤ} {w h : ℕ} {ω : Config} {l r : Site}
    (p : Walk (openSites (shiftConfig (x,y) ω) ∩ axisRectangle 0 0 w h) l r) :
    Walk (openSites ω ∩ axisRectangle x y w h) ((x,y)+l) ((x,y)+r) := by
  apply p.add_left
  intro z hz
  refine ⟨hz.1,?_⟩
  have h₁ : 0 ≤ z.1 := hz.2.1.1
  have h₂ : z.1 ≤ (w:ℤ) := by simpa using hz.2.1.2
  have h₃ : 0 ≤ z.2 := hz.2.2.1
  have h₄ : z.2 ≤ (h:ℤ) := by simpa using hz.2.2.2
  change (x ≤ x+z.1 ∧ x+z.1 ≤ x+(w:ℤ)) ∧ (y ≤ y+z.2 ∧ y+z.2 ≤ y+(h:ℤ))
  omega

private theorem horizontalRect_shift_subset (x y : ℤ) (w h : ℕ) :
    shiftConfig (x,y) ⁻¹' horizontalRect 0 0 w h ⊆ horizontalRect x y w h := by
  rintro ω ⟨l,r,hl,hr,p⟩
  refine ⟨(x,y)+l,(x,y)+r,?_,?_,shift_walk p⟩
  · change x+l.1 = x
    omega
  · change x+r.1 = x+(w:ℤ)
    omega

private theorem verticalRect_shift_subset (x y : ℤ) (w h : ℕ) :
    shiftConfig (x,y) ⁻¹' verticalRect 0 0 w h ⊆ verticalRect x y w h := by
  rintro ω ⟨b,t,hb,ht,p⟩
  refine ⟨(x,y)+b,(x,y)+t,?_,?_,shift_walk p⟩
  · change y+b.2 = y
    omega
  · change y+t.2 = y+(h:ℤ)
    omega

theorem horizontalRect_shift_lower (x y : ℤ) (w h : ℕ) :
    (siteLaw critical).real (horizontalRect 0 0 w h) ≤ (siteLaw critical).real (horizontalRect x y w h) :=
  ((measurePreserving_shiftConfig critical (x,y)).measureReal_preimage
    ((local_horizontalRect 0 0 w h).measurableSet (axisRectangle_finite 0 0 w h)).nullMeasurableSet).symm.le.trans
      (measureReal_mono (horizontalRect_shift_subset x y w h))

theorem verticalRect_shift_lower (x y : ℤ) (w h : ℕ) :
    (siteLaw critical).real (verticalRect 0 0 w h) ≤ (siteLaw critical).real (verticalRect x y w h) :=
  ((measurePreserving_shiftConfig critical (x,y)).measureReal_preimage
    ((local_verticalRect 0 0 w h).measurableSet (axisRectangle_finite 0 0 w h)).nullMeasurableSet).symm.le.trans
      (measureReal_mono (verticalRect_shift_subset x y w h))

private theorem stripCross_eq (n : ℕ) :
    stripCross n = horizontalRect 0 0 (803*n) n := by
  have hs : strip n = axisRectangle 0 0 (803*n) n := by
    ext z
    simp only [strip,axisRectangle,mem_ofPred_eq,mem_prod,mem_Icc,zero_add,and_assoc]
  simp [stripCross,horizontalRect,hs]

private theorem strip_square_subset {n : ℕ} (hn : 1 ≤ n) :
    stripCross n ⊆ horizontalRect 0 0 n n := by
  rw [stripCross_eq]
  rintro ω ⟨l,r,hl,hr,w⟩
  have hR : (n:ℤ) ≤ r.1 := by simp only [zero_add] at hr; omega
  obtain ⟨a,b,ha,hb,p⟩ := w.crosses_coordinate_slab (by omega : (0:ℤ) < n) hl.le hR
  refine ⟨a,b,ha,by simpa using hb,p.mono ?_⟩
  intro z hz
  exact ⟨hz.1.1,⟨⟨hz.2.1,by simpa using hz.2.2⟩,hz.1.2.2⟩⟩

private theorem verticalSquare_of_swap (n : ℕ) :
    orientConfig true false ⁻¹' horizontalRect 0 0 n n ⊆ verticalRect 0 0 n n := by
  rintro ω ⟨l,r,hl,hr,p⟩
  refine ⟨orientSite true false l,orientSite true false r,hl,hr,
    p.orient_of_mapsTo true false ?_⟩
  intro z hz
  exact ⟨hz.1,⟨hz.2.2,hz.2.1⟩⟩

theorem AttachmentRSW.verticalSquare {p : ℝ} (rs : AttachmentRSW p)
    {n : ℕ} (hn : 1 ≤ n) (x y : ℤ) :
    p ≤ (siteLaw critical).real (verticalRect x y n n) := by
  let μ := siteLaw critical
  calc
    p ≤ μ.real (stripCross n) := rs.across n hn
    _ ≤ μ.real (horizontalRect 0 0 n n) := measureReal_mono (strip_square_subset hn)
    _ = μ.real (orientConfig true false ⁻¹' horizontalRect 0 0 n n) :=
      ((measurePreserving_orientConfig true false critical).measureReal_preimage
        ((local_horizontalRect 0 0 n n).measurableSet (axisRectangle_finite 0 0 n n)).nullMeasurableSet).symm
    _ ≤ μ.real (verticalRect 0 0 n n) := measureReal_mono (verticalSquare_of_swap n)
    _ ≤ μ.real (verticalRect x y n n) := verticalRect_shift_lower x y n n

theorem AttachmentRSW.translatedStrip {p : ℝ} (rs : AttachmentRSW p)
    {n : ℕ} (hn : 1 ≤ n) (x y : ℤ) :
    p ≤ (siteLaw critical).real (horizontalRect x y (803*n) n) :=
  (stripCross_eq n ▸ rs.across n hn).trans (horizontalRect_shift_lower x y (803*n) n)

theorem AttachmentRSW.stitchedStrip {p : ℝ} (rs : AttachmentRSW p)
    {n : ℕ} (hn : 1 ≤ n) (x y : ℤ) (k : ℕ) :
    p^(2*k+1) ≤ (siteLaw critical).real (horizontalRect x y (803*n+k*(802*n)) n) := by
  let μ := siteLaw critical
  induction k with
  | zero => simpa using rs.translatedStrip hn x y
  | succ k ih =>
    let w := 803*n+k*(802*n)
    let o : ℤ := x+((w-n:ℕ):ℤ)
    let E := horizontalRect x y w n
    let F := horizontalRect o y (803*n) n
    let G := verticalRect o y n n
    have EF : p ≤ μ.real F := rs.translatedStrip hn o y
    have EG : p ≤ μ.real G := rs.verticalSquare hn o y
    have fE := axisRectangle_finite x y w n
    have fF := axisRectangle_finite o y (803*n) n
    have fG := axisRectangle_finite o y n n
    have lE := local_horizontalRect x y w n
    have lF := local_horizontalRect o y (803*n) n
    have lG := local_verticalRect o y n n
    have uE := upper_horizontalRect x y w n
    have uF := upper_horizontalRect o y (803*n) n
    have uG := upper_verticalRect o y n n
    have L : p^2 ≤ μ.real (F ∩ G) := by
      rw [pow_two]
      exact (mul_le_mul EF EG rs.pos.le measureReal_nonneg).trans
        (critical_harris fF fG uF uG lF lG)
    have hw : n ≤ w := by dsimp [w]; omega
    have hv : n ≤ 803*n := by omega
    have sub : E ∩ (F ∩ G) ⊆ horizontalRect x y (w+(803*n-n)) n :=
      fun _ hh => horizontalRect_glue (by omega) hw hv hh.1 hh.2.1 hh.2.2
    have hW : w+(803*n-n) = 803*n+(k+1)*(802*n) := by
      dsimp [w]
      rw [Nat.add_mul,one_mul]
      omega
    rw [← hW,show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
    exact ((mul_le_mul ih L (pow_nonneg rs.pos.le _) measureReal_nonneg).trans
      (critical_harris fE (fF.union fG) uE (uF.inter uG) lE (lF.inter lG))).trans
        (measureReal_mono sub)

private theorem stitched_subset_window {n : ℕ} (hn : 1 ≤ n) :
    horizontalRect (25*n:ℕ) 0 (803*n+200*(802*n)) n ⊆ extendedCrossing n := by
  rintro ω ⟨l,r,hl,hr,p⟩
  have h1 : (25*n:ℕ) < (160600*n:ℕ) := by omega
  have h2 : ((160600*n:ℕ):ℤ) ≤ r.1 := by omega
  obtain ⟨a,b,ha,hb,w⟩ := p.crosses_coordinate_slab (by exact_mod_cast h1) hl.le h2
  refine ⟨a,b,ha,hb,w.mono ?_⟩
  intro z hz
  exact ⟨hz.1.1,hz.2.1,hz.2.2,hz.1.2.2.1,by simpa using hz.1.2.2.2⟩

/-- No additional RSW-scale assumption for the longer window: the
existing 803-by-1 crossing gives an explicit lower bound. -/
theorem AttachmentRSW.windowCrossRSW {p : ℝ} (rs : AttachmentRSW p) : WindowCrossRSW (p^401) :=
  ⟨pow_pos rs.pos _,fun n hn =>
    (rs.stitchedStrip hn (25*n:ℕ) 0 200).trans (measureReal_mono (stitched_subset_window hn))⟩

#print axioms AttachmentRSW.windowCrossRSW

end
end KiwiLean.R398.Arm

