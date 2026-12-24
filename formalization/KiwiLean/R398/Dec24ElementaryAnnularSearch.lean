import KiwiLean.R398.Dec23RectangleCylinders
import KiwiLean.R398.WiredAttachment
import KiwiLean.R398.ArmMeasure
import KiwiLean.R398.RSWAnnularGeometry
import KiwiLean.R398.CircuitStage

/-! A single ordinary fixed-aspect crossing bound supplies both
attachment circuits and the common-circuit search law. Large
annuli use four crossing rectangles; a finite all-open box gives
a uniform bound at smaller search scales. -/

namespace KiwiLean.R398.Arm

open Set MeasureTheory
open KiwiLean.R404.Triangular
open scoped Classical ENNReal
noncomputable section

/-- Only one unconditioned RSW bound on an actual 803-by-1
axis-coordinate rectangle, and no circuit or annular estimates. -/
structure StripRSW (p : ℝ) : Prop where
  pos : 0 < p
  lower : ∀ n : ℕ, 1 ≤ n → p ≤ (siteLaw critical).real (stripCross n)

theorem AttachmentRSW.stripRSW {p : ℝ} (rs : AttachmentRSW p) : StripRSW p :=
  ⟨rs.pos,rs.across⟩

private theorem strip_crops {w n : ℕ} (hw : 0 < w) (hwn : w ≤ 803*n) :
    stripCross n ⊆ horizontalRect 0 0 w n := by
  rintro ω ⟨l,r,hl,hr,p⟩
  have hright : (w:ℤ) ≤ r.1 := by omega
  obtain ⟨a,b,ha,hb,q⟩ := p.crosses_coordinate_slab (by omega : (0:ℤ) < w) hl.le hright
  refine ⟨a,b,ha,by simpa using hb,q.mono ?_⟩
  intro z hz
  exact ⟨hz.1.1,⟨⟨hz.2.1,by simpa using hz.2.2⟩,
    ⟨hz.1.2.2.2.1,by simpa using hz.1.2.2.2.2⟩⟩⟩

theorem StripRSW.horizontal_lower {p : ℝ} (rs : StripRSW p)
    {w n : ℕ} (hn : 1 ≤ n) (hw : 0 < w) (hwn : w ≤ 803*n) (x y : ℤ) :
    p ≤ (siteLaw critical).real (horizontalRect x y w n) :=
  ((rs.lower n hn).trans (measureReal_mono (strip_crops hw hwn))).trans (horizontalRect_shift_lower x y w n)

private theorem transpose_crossings (w h : ℕ) :
    orientConfig true false ⁻¹' horizontalRect 0 0 w h ⊆ verticalRect 0 0 h w := by
  rintro ω ⟨l,r,hl,hr,p⟩
  refine ⟨orientSite true false l,orientSite true false r,hl,hr,
    p.orient_of_mapsTo true false ?_⟩
  intro z hz
  exact ⟨hz.1,⟨hz.2.2,hz.2.1⟩⟩

theorem StripRSW.vertical_lower {p : ℝ} (rs : StripRSW p)
    {w n : ℕ} (hn : 1 ≤ n) (hw : 0 < w) (hwn : w ≤ 803*n) (x y : ℤ) :
    p ≤ (siteLaw critical).real (verticalRect x y n w) := by
  let μ := siteLaw critical
  calc
    p ≤ μ.real (horizontalRect 0 0 w n) := rs.horizontal_lower hn hw hwn 0 0
    _ = μ.real (orientConfig true false ⁻¹' horizontalRect 0 0 w n) :=
      ((measurePreserving_orientConfig true false critical).measureReal_preimage
        ((local_horizontalRect 0 0 w n).measurableSet (axisRectangle_finite 0 0 w n)).nullMeasurableSet).symm
    _ ≤ μ.real (verticalRect 0 0 n w) := measureReal_mono (transpose_crossings w n)
    _ ≤ μ.real (verticalRect x y n w) := verticalRect_shift_lower x y n w

theorem StripRSW.squareSides_lower {p : ℝ} (rs : StripRSW p)
    {r k : ℕ} (hk : 0 < k) (hm : k < r) (hw : 2*r ≤ 803*k) :
    p^4 ≤ (siteLaw critical).real (squareSideTests r k) := by
  let μ := siteLaw critical
  let m : ℤ := r
  let d : ℤ := k
  let B := horizontalRect (-m) (-m) (2*r) k
  let T := horizontalRect (-m) (m-d) (2*r) k
  let L := verticalRect (-m) (-m) k (2*r)
  let R := verticalRect (m-d) (-m) k (2*r)
  have fB := axisRectangle_finite (-m) (-m) (2*r) k
  have fT := axisRectangle_finite (-m) (m-d) (2*r) k
  have fL := axisRectangle_finite (-m) (-m) k (2*r)
  have fR := axisRectangle_finite (m-d) (-m) k (2*r)
  have bB := local_horizontalRect (-m) (-m) (2*r) k
  have bT := local_horizontalRect (-m) (m-d) (2*r) k
  have bL := local_verticalRect (-m) (-m) k (2*r)
  have bR := local_verticalRect (m-d) (-m) k (2*r)
  have uB := upper_horizontalRect (-m) (-m) (2*r) k
  have uT := upper_horizontalRect (-m) (m-d) (2*r) k
  have uL := upper_verticalRect (-m) (-m) k (2*r)
  have uR := upper_verticalRect (m-d) (-m) k (2*r)
  have hpB : p ≤ μ.real B := rs.horizontal_lower hk (by omega) hw (-m) (-m)
  have hpT : p ≤ μ.real T := rs.horizontal_lower hk (by omega) hw (-m) (m-d)
  have hpL : p ≤ μ.real L := rs.vertical_lower hk (by omega) hw (-m) (-m)
  have hpR : p ≤ μ.real R := rs.vertical_lower hk (by omega) hw (m-d) (-m)
  have pLR : p^2 ≤ μ.real (L ∩ R) := by
    rw [pow_two]
    exact (mul_le_mul hpL hpR rs.pos.le measureReal_nonneg).trans
      (critical_harris fL fR uL uR bL bR)
  have pTLR : p^3 ≤ μ.real (T ∩ (L ∩ R)) := by
    rw [show p^3 = p*(p^2) by ring]
    exact (mul_le_mul hpT pLR (sq_nonneg p) measureReal_nonneg).trans
      (critical_harris fT (fL.union fR) uT (uL.inter uR) bT (bL.inter bR))
  rw [show p^4 = p*(p^3) by ring]
  exact (mul_le_mul hpB pTLR (pow_nonneg rs.pos.le _) measureReal_nonneg).trans
    (critical_harris fB (fT.union (fL.union fR)) uB (uT.inter (uL.inter uR)) bB (bT.inter (bL.inter bR)))

private theorem squareSides_subset_openCircuit {r k a b : ℕ} (hk : 0 < k) (hr : k < r)
    (a_lt : a < r-k) (r_le : r ≤ b) : squareSideTests r k ⊆ openCircuit a b := by
  intro ω hω
  obtain ⟨C,hC,h⟩ := squareSideTests_surrounds hk hr hω
  exact ⟨C,hC,fun x hx => let ⟨h₁,h₂,h₃⟩ := h x hx; ⟨a_lt.trans_le h₁,h₂.trans r_le,h₃⟩⟩

private theorem squareSides_subset_trial {n r k : ℕ} (hk : 0 < k) (hr : k < r)
    (hn : n/2 ≤ r-k) (hR : r ≤ n) : squareSideTests r k ⊆ trialSuccess n := by
  intro ω hω
  obtain ⟨C,hC,h⟩ := squareSideTests_surrounds hk hr hω
  exact ⟨⟨C,hC,fun x hx => let ⟨h₁,h₂,_⟩ := h x hx; ⟨hn.trans h₁,h₂.trans hR⟩⟩,
    fun x hx => (h x hx).2.2⟩

theorem StripRSW.attachment {p : ℝ} (rs : StripRSW p) : AttachmentRSW (p^4) := by
  refine ⟨pow_pos rs.pos _,?_,?_,?_⟩
  · intro n hn
    have H := rs.squareSides_lower (r := 20*n) (k := n) (by omega) (by omega) (by omega)
    exact H.trans (measureReal_mono (squareSides_subset_openCircuit (by omega) (by omega) (by omega) (by omega)))
  · intro n hn
    have H := rs.squareSides_lower (r := 403*n) (k := 2*n) (by omega) (by omega) (by omega)
    exact H.trans (measureReal_mono (squareSides_subset_openCircuit (by omega) (by omega) (by omega) (by omega)))
  · intro n hn
    have p1 : p ≤ 1 := (rs.lower 1 le_rfl).trans measureReal_le_one
    exact (pow_le_of_le_one rs.pos.le p1 (by decide : 4 ≠ 0)).trans (rs.lower n hn)

private theorem squareSideTests_of_open_box {r k : ℕ} (hk : k ≤ r)
    {ω : Config} (hω : boxAround 0 r ⊆ openSites ω) : ω ∈ squareSideTests r k := by
  let m : ℤ := r
  let d : ℤ := k
  have cast : -m+((2*r:ℕ):ℤ)=m := by dsimp [m]; omega
  have box' {z : Site} (hx : -(r:ℤ) ≤ z.1 ∧ z.1 ≤ (r:ℤ))
      (hy : -(r:ℤ) ≤ z.2 ∧ z.2 ≤ (r:ℤ)) : z ∈ boxAround 0 r := by
    simpa only [boxAround_eq_prod, mem_prod, mem_Icc, Prod.fst_zero, Prod.snd_zero,zero_add,zero_sub]
      using And.intro hx hy
  have row {a : ℤ} (ha : -m ≤ a) (ha' : a+d ≤ m) : ω ∈ horizontalRect (-m) a (2*r) k := by
    have hm : -m ≤ m := by dsimp [m]; omega
    have p : Walk (Icc (-m) m ×ˢ ({a} : Set ℤ) : Set Site) (-m,a) (m,a) :=
      walk_integer_row (mem_singleton _) ⟨le_rfl,hm⟩ ⟨hm,le_rfl⟩
    refine ⟨(-m,a),(m,a),rfl,cast.symm,p.mono ?_⟩
    intro z hz
    have e : z.2=a := hz.2
    have hZ : -m ≤ z.2 ∧ z.2 ≤ m := by dsimp [d] at ha'; omega
    refine ⟨hω (box' hz.1 hZ),⟨?_,?_⟩⟩
    · exact ⟨hz.1.1,cast.symm ▸ hz.1.2⟩
    · exact ⟨e.symm.le,by rw [e]; omega⟩
  have col {a : ℤ} (ha : -m ≤ a) (ha' : a+d ≤ m) : ω ∈ verticalRect a (-m) k (2*r) := by
    have hm : -m ≤ m := by dsimp [m]; omega
    have p : Walk (({a} : Set ℤ) ×ˢ Icc (-m) m : Set Site) (a,-m) (a,m) :=
      walk_integer_column (mem_singleton _) ⟨le_rfl,hm⟩ ⟨hm,le_rfl⟩
    refine ⟨(a,-m),(a,m),rfl,cast.symm,p.mono ?_⟩
    intro z hz
    have e : z.1=a := hz.1
    have hZ : -m ≤ z.1 ∧ z.1 ≤ m := by dsimp [d] at ha'; omega
    refine ⟨hω (box' hZ hz.2),⟨?_,?_⟩⟩
    · exact ⟨e.symm.le,by rw [e]; omega⟩
    · exact ⟨hz.2.1,cast.symm ▸ hz.2.2⟩
  have h₀ : -m+d ≤ m := by dsimp [m,d]; omega
  have h₁ : -m ≤ m-d := by omega
  have h₂ : m-d+d ≤ m := by omega
  exact ⟨row le_rfl h₀,row h₁ h₂,col le_rfl h₀,col h₁ h₂⟩

theorem StripRSW.annularSearch {p : ℝ} (rs : StripRSW p) : ∃ q : ℝ, AnnularSearchRSW q := by
  let μ := siteLaw critical
  let S := (finite_boxAround 0 2000).toFinset
  let E := (S : Set Site).pi (fun _ => ({true} : Set Bool))
  have pE : 0 < μ.real E := by unfold E; rw [all_open]; positivity
  refine ⟨min (p^4) (μ.real E),lt_min (pow_pos rs.pos _) pE,?_⟩
  intro n hn
  by_cases large : 2000 ≤ n
  · let k := n/500
    let r := 401*k
    have hk : 0 < k := by dsimp [k]; omega
    have hr : k < r := by dsimp [r]; omega
    have hw : 2*r ≤ 803*k := by dsimp [r]; omega
    have lo : n/2 ≤ r-k := by dsimp [r,k]; omega
    have hi : r ≤ n := by dsimp [r,k]; omega
    exact (min_le_left _ _).trans ((rs.squareSides_lower hk hr hw).trans
      (measureReal_mono (squareSides_subset_trial hk hr lo hi)))
  · refine (min_le_right _ _).trans (measureReal_mono ?_)
    intro ω hω
    have box : boxAround 0 n ⊆ openSites ω := by
      intro z hz
      have hz' : z ∈ boxAround 0 2000 :=
        (mem_boxAround_zero.mpr ((mem_boxAround_zero.mp hz).trans (by omega)))
      exact hω z (by simpa [S] using hz')
    exact squareSides_subset_trial (r := n) (k := 1) (by omega) (by omega) (by omega) le_rfl
      (squareSideTests_of_open_box (by omega) box)

#print axioms StripRSW.attachment
#print axioms StripRSW.annularSearch

end
end KiwiLean.R398.Arm


