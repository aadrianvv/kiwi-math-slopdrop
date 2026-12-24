import KiwiLean.R398.SkewMirrorPaste
import KiwiLean.R398.HexSquareHalf

/-! A fixed finite skew-board experiment for one lowest crosscut.
The original crosscut is treated as an open wire; the part mirrored
across the seam has the complementary color. The exterior terminals
are spaced away from the original two inclined boundary rows. -/

namespace KiwiLean.R404.Triangular.RectangleCrossing

open Set Relation Function MeasureTheory
open scoped ENNReal Classical
noncomputable section

private theorem joined_skew_column {s : ℕ} (g : RectangleCrossing s) {x : Site} (a : ℤ)
    (hx : (s:ℤ) ≤ x.1 ∧ x.1 ≤ 2*(s:ℤ))
    (off : ∀ z ∈ g.vertices, z.1=x.1 → z.2 ∉ Icc (min x.2 a) (max x.2 a)) :
    JoinedIn (exteriorBand s ∩ g.traceᶜ) (sitePoint x) (sitePoint (x.1,a)) := by
  let W : Set Site := ({x.1} : Set ℤ) ×ˢ Icc (min x.2 a) (max x.2 a)
  have p : Walk W (x.1,x.2) (x.1,a) := walk_integer_column (mem_singleton _)
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
  apply g.joinedIn_of_disjoint_walk _ _ ((Prod.eta x) ▸ p)
  · intro z hz
    have e : z.1=x.1 := hz.1
    change (s:ℝ) ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ 2*(s:ℝ)
    rw [e]
    exact_mod_cast hx
  · exact Set.disjoint_left.mpr fun z hz hv => off z hv hz.1 hz.2

theorem upper_of_skewHeight {s : ℕ} (g : RectangleCrossing s) {x : Site} {H : ℤ}
    (hx : (s:ℤ) ≤ x.1 ∧ x.1 ≤ 2*(s:ℤ)) (ht : H < skewHeight x)
    (h : ∀ z ∈ g.vertices, skewHeight z ≤ H) : sitePoint x ∈ g.upperPlane := by
  let a := max x.2 (3*(s:ℤ)+1)
  have he : x.2 ≤ a := le_max_left _ _
  have top : 3*(s:ℝ) < (a:ℝ) := by
    exact_mod_cast ((show 3*(s:ℤ)<3*(s:ℤ)+1 by omega).trans_le (le_max_right x.2 (3*(s:ℤ)+1)))
  refine ⟨sitePoint (x.1,a),top,g.joined_skew_column a hx ?_⟩
  intro z hz eq ihn
  have hh := h z hz
  have hl := ihn.1
  rw [min_eq_left he] at hl
  dsimp only [skewHeight] at hh ht
  omega

theorem lower_of_skewHeight {s : ℕ} (g : RectangleCrossing s) {x : Site} {H : ℤ}
    (hx : (s:ℤ) ≤ x.1 ∧ x.1 ≤ 2*(s:ℤ)) (ht : skewHeight x < H)
    (h : ∀ z ∈ g.vertices, H ≤ skewHeight z) : sitePoint x ∈ g.lowerPlane := by
  let a := min x.2 (-(3*(s:ℤ))-1)
  have he : a ≤ x.2 := min_le_left _ _
  have bot : (a:ℝ) < -(3*(s:ℝ)) := by
    exact_mod_cast ((min_le_right x.2 (-(3*(s:ℤ))-1)).trans_lt (by omega))
  refine ⟨sitePoint (x.1,a),bot,g.joined_skew_column a hx ?_⟩
  intro z hz eq ihn
  have hh := h z hz
  have hl := ihn.2
  rw [max_eq_left he] at hl
  dsimp only [skewHeight] at hh ht
  omega

structure MirrorFrame (s : ℕ) where
  positive : 0 < s
  g : RectangleCrossing s
  lo : ℤ
  hi : ℤ
  bounds : ∀ z ∈ g.vertices, lo+2 ≤ skewHeight z ∧ skewHeight z ≤ hi-2

namespace MirrorFrame

variable {s : ℕ} (M : MirrorFrame s)

def l (_M : MirrorFrame s) : ℤ := s
def seam (_M : MirrorFrame s) : ℤ := 2*(s:ℤ)
def r (_M : MirrorFrame s) : ℤ := 3*(s:ℤ)
def xL : ℤ := M.l-1
def xR : ℤ := M.r+1
def yL : ℤ := (M.g.path 0).2
def yR : ℤ := M.xL+M.yL-M.seam
def reflect (z : Site) : Site := reflectSkew M.seam z
def sites := skewSites M.xL M.xR M.lo M.hi
def physical := skewSites M.l M.r M.lo M.hi
def faces := skewHexFaces M.xL M.xR M.lo M.hi

theorem l_seam_r : M.l < M.seam ∧ M.seam < M.r := by
  have := M.positive
  dsimp only [l,seam,r]
  omega

theorem xL_lt_l : M.xL < M.l := by dsimp [xL]; omega
theorem r_lt_xR : M.r < M.xR := by dsimp [xR]; omega
theorem reflect_u (z : Site) : (M.reflect z).1 = 2*M.seam-z.1 := rfl
theorem reflect_v (z : Site) : (M.reflect z).2 = z.1+z.2-M.seam := rfl
theorem reflect_height (z : Site) : skewHeight (M.reflect z) = skewHeight z := skewHeight_reflectSkew _ _
theorem reflect_reflect (z : Site) : M.reflect (M.reflect z) = z := reflectSkew_involutive _ _
theorem r_reflect : 2*M.seam-M.r=M.l := by dsimp [l,seam,r]; omega
theorem xR_reflect : 2*M.seam-M.xR=M.xL := by dsimp [xL,xR,l,seam,r]; omega
theorem xL_reflect : 2*M.seam-M.xL=M.xR := by dsimp [xL,xR,l,seam,r]; omega
theorem band_room : M.lo+4 ≤ M.hi := by
  have e := M.bounds (M.g.path 0) ⟨0,rfl⟩
  omega
theorem height_left : skewHeight (M.g.path 0) = M.l+2*M.yL := by
  simp only [skewHeight,yL,l,M.g.left]
theorem left_height : M.lo+2 ≤ M.l+2*M.yL ∧ M.l+2*M.yL ≤ M.hi-2 := by
  rw [← M.height_left]
  exact M.bounds _ ⟨0,rfl⟩

theorem reflect_sites {z : Site} (h : z ∈ M.sites) : M.reflect z ∈ M.sites := by
  have h₀ : M.xL ≤ z.1 := h.1
  have h₁ : z.1 ≤ M.xR := h.2.1
  refine ⟨?_,?_,?_,?_⟩
  · rw [M.reflect_u,← M.xR_reflect]
    omega
  · rw [M.reflect_u,← M.xL_reflect]
    omega
  · rw [M.reflect_height]
    exact h.2.2.1
  · rw [M.reflect_height]
    exact h.2.2.2

def forcedOpen : Set Site := {z |
  (z.1 = M.xL ∧ z.2 ≤ M.yL) ∨ (z.1 = M.xR ∧ M.yR < z.2) ∨
    (M.l ≤ z.1 ∧ z.1 < M.seam ∧ sitePoint z ∉ M.g.upperPlane) ∨
      (M.seam < z.1 ∧ z.1 ≤ M.r ∧ M.hi-1 ≤ skewHeight z)}

theorem above {z : Site} (hz : M.l ≤ z.1 ∧ z.1 ≤ M.seam) (hH : M.hi-1 ≤ skewHeight z) :
    sitePoint z ∈ M.g.upperPlane :=
  M.g.upper_of_skewHeight hz (by omega : M.hi-2 < skewHeight z) (fun u hu => (M.bounds u hu).2)

theorem below {z : Site} (hz : M.l ≤ z.1 ∧ z.1 ≤ M.seam) (hH : skewHeight z ≤ M.lo+1) :
    sitePoint z ∉ M.g.upperPlane :=
  fun t => Set.disjoint_left.mp M.g.upper_lower_disjoint t
    (M.g.lower_of_skewHeight hz (by omega : skewHeight z < M.lo+2) (fun u hu => (M.bounds u hu).1))

theorem forced_disjoint {z : Site} (h : z ∈ M.forcedOpen) :
    M.reflect z ∉ M.forcedOpen := by
  intro hr
  have u := M.reflect_u z
  have v := M.reflect_v z
  have k := M.reflect_height z
  have h₀ := M.l_seam_r.1
  have h₁ := M.l_seam_r.2
  have hL : M.xL = M.l-1 := rfl
  have hR : M.xR = M.r+1 := rfl
  have hS : M.xL+M.xR=2*M.seam := by dsimp [xL,xR,l,r,seam]; omega
  have yR : M.yR = M.xL+M.yL-M.seam := rfl
  rcases h with h|h|h|h <;> rcases hr with hr|hr|hr|hr <;> try omega
  · exact h.2.2 (M.above ⟨h.1,h.2.1.le⟩ (by omega))
  · exact hr.2.2 (M.above ⟨hr.1,hr.2.1.le⟩ (by omega))

def paint (ω : Config) (z : Site) : Bool :=
  if z ∈ M.forcedOpen then true else if M.reflect z ∈ M.forcedOpen then false else ω z

theorem paint_true {ω : Config} {z : Site} (h : z ∈ M.forcedOpen) : M.paint ω z = true := by
  rw [paint,ite_eq_left h]

theorem paint_false {ω : Config} {z : Site} (h : M.reflect z ∈ M.forcedOpen) :
    M.paint ω z = false := by
  rw [paint,ite_eq_right (fun k => M.forced_disjoint k h),ite_eq_left h]

theorem paint_raw {ω : Config} {z : Site} (h : z ∉ M.forcedOpen) (h' : M.reflect z ∉ M.forcedOpen) :
    M.paint ω z = ω z := by rw [paint,ite_eq_right h,ite_eq_right h']

theorem paint_dual (ω : Config) (z : Site) :
    M.paint (reflectSkewConfig M.seam (R398.flipColors ω)) z = !(M.paint ω (M.reflect z)) := by
  by_cases h : z ∈ M.forcedOpen
  · rw [M.paint_true h,M.paint_false (by rw [M.reflect_reflect]; exact h)]
    rfl
  · by_cases hr : M.reflect z ∈ M.forcedOpen
    · rw [M.paint_false hr,M.paint_true hr]
      rfl
    · rw [M.paint_raw h hr,M.paint_raw hr (by rw [M.reflect_reflect]; exact h)]
      rfl

theorem paint_left_true {ω : Config} {z : Site} (h : z.1=M.xL) (hy : z.2≤M.yL) :
    M.paint ω z = true := M.paint_true (Or.inl ⟨h,hy⟩)

theorem paint_left_false {ω : Config} {z : Site} (h : z.1=M.xL) (hy : M.yL<z.2) :
    M.paint ω z = false := M.paint_false (Or.inr (Or.inl ⟨by rw [M.reflect_u,h,M.xL_reflect],
      by rw [M.reflect_v,h]; dsimp [yR]; omega⟩))

theorem paint_right_false {ω : Config} {z : Site} (h : z.1=M.xR) (hy : z.2≤M.yR) :
    M.paint ω z = false := M.paint_false (Or.inl ⟨by rw [M.reflect_u,h,M.xR_reflect],by
      rw [M.reflect_v,h]
      have hR := M.xR_reflect
      dsimp [yR] at hy
      omega⟩)

theorem paint_right_true {ω : Config} {z : Site} (h : z.1=M.xR) (hy : M.yR<z.2) :
    M.paint ω z = true := M.paint_true (Or.inr (Or.inl ⟨h,hy⟩))

theorem paint_roof_left {ω : Config} {z : Site} (h₁ : M.xL≤z.1) (h₂ : z.1<M.seam)
    (hh : M.hi-1≤skewHeight z) : M.paint ω z = false := by
  by_cases h : z.1=M.xL
  · apply M.paint_left_false h
    have b := M.left_height.2
    have hL : M.xL=M.l-1 := rfl
    dsimp only [skewHeight] at hh
    omega
  · apply M.paint_false
    have rl := M.r_reflect
    have xl : M.xL=M.l-1 := rfl
    exact Or.inr (Or.inr (Or.inr ⟨by rw [M.reflect_u]; omega,by rw [M.reflect_u]; omega,
      by rw [M.reflect_height]; exact hh⟩))

theorem paint_roof_right {ω : Config} {z : Site} (h₁ : M.seam<z.1) (h₂ : z.1≤M.xR)
    (hh : M.hi-1≤skewHeight z) : M.paint ω z = true := by
  by_cases h : z.1=M.xR
  · apply M.paint_right_true h
    have t := M.left_height.2
    have e := M.xR_reflect
    have hl : M.xL=M.l-1 := rfl
    dsimp only [skewHeight] at hh
    dsimp [yR]
    omega
  · apply M.paint_true
    have hx : M.xR=M.r+1 := rfl
    exact Or.inr (Or.inr (Or.inr ⟨h₁,by omega,hh⟩))

theorem paint_floor_left {ω : Config} {z : Site} (h₁ : M.xL≤z.1) (h₂ : z.1<M.seam)
    (hh : skewHeight z≤M.lo+1) : M.paint ω z = true := by
  by_cases h : z.1=M.xL
  · apply M.paint_left_true h
    have b := M.left_height.1
    have hL : M.xL=M.l-1 := rfl
    dsimp only [skewHeight] at hh
    omega
  · apply M.paint_true
    have hl : M.xL=M.l-1 := rfl
    exact Or.inr (Or.inr (Or.inl ⟨by omega,h₂,M.below ⟨by omega,h₂.le⟩ hh⟩))

theorem paint_floor_right {ω : Config} {z : Site} (h₁ : M.seam<z.1) (h₂ : z.1≤M.xR)
    (hh : skewHeight z≤M.lo+1) : M.paint ω z = false := by
  by_cases h : z.1=M.xR
  · apply M.paint_right_false h
    have t := M.left_height.1
    have e := M.xR_reflect
    have hl : M.xL=M.l-1 := rfl
    dsimp only [skewHeight] at hh
    dsimp [yR]
    omega
  · apply M.paint_false
    have rl := M.r_reflect
    have rR : M.xR=M.r+1 := rfl
    have u := M.reflect_u z
    have a₁ : M.l ≤ (M.reflect z).1 := by omega
    have a₂ : (M.reflect z).1 < M.seam := by omega
    exact Or.inr (Or.inr (Or.inl ⟨a₁,a₂,M.below ⟨a₁,a₂.le⟩ (by rwa [M.reflect_height])⟩))

end MirrorFrame

end
end KiwiLean.R404.Triangular.RectangleCrossing

