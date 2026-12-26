import KiwiLean.R404.Dec26HoneycombAffineClock

/-! A true enclosing competitor at arbitrary positive mesh 1/R. The
outer axial translates are floor/ceiling, not a homothetic approximation
to a nearest boundary edge. Each Cartesian corner moves by ≤2/R. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
open Set unitInterval KiwiLean.R404.OrdinaryPolygon
open scoped unitInterval

def outerBoard (R : ℝ) (a b : ℝ × ℝ) : Rect :=
  ⟨⌊R*a.1⌋,⌈R*b.1⌉,⌊R*a.2⌋,⌈R*b.2⌉⟩

def exactCorner (a b : ℝ × ℝ) : Side → ℝ × ℝ
  | .south => a | .east => (b.1,a.2)
  | .north => b | .west => (a.1,b.2)

theorem outer_ordered {a b : ℝ × ℝ} (ab : a.1≤b.1 ∧ a.2≤b.2) {R : ℝ} (rp : 0<R) :
    (outerBoard R a b).xlo≤(outerBoard R a b).xhi ∧ (outerBoard R a b).ylo≤(outerBoard R a b).yhi := by
  have edge {u v : ℝ} (h : u ≤ v) : ⌊R*u⌋ ≤ ⌈R*v⌉ :=
    (Int.floor_mono (mul_le_mul_of_nonneg_left h rp.le)).trans (Int.floor_le_ceil (R*v))
  exact ⟨edge ab.1,edge ab.2⟩

theorem outer_corner_error (R : ℝ) (a b : ℝ × ℝ) (s : Side) :
    |(corner (outerBoard R a b) s).1-R*(exactCorner a b s).1|≤1 ∧
    |(corner (outerBoard R a b) s).2-R*(exactCorner a b s).2|≤1 := by
  have lf (x : ℝ) : |(⌊x⌋:ℝ)-x|≤1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one x]
  have up (x : ℝ) : |(⌈x⌉:ℝ)-x|≤1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.le_ceil _))]
    linarith only [Int.ceil_lt_add_one x]
  cases s with
  | south => exact ⟨lf (R*a.1),lf (R*a.2)⟩
  | east => exact ⟨up (R*b.1),lf (R*a.2)⟩
  | north => exact ⟨up (R*b.1),up (R*b.2)⟩
  | west => exact ⟨lf (R*a.1),up (R*b.2)⟩

theorem outer_encloses {a b : ℝ × ℝ} {R : ℝ} (rp : 0<R) (x : Site)
    (hx : a.1 < x.1/R ∧ x.1/R < b.1 ∧ a.2 < x.2/R ∧ x.2/R < b.2) :
    x ∈ (outerBoard R a b).sites := by
  obtain ⟨x₁,x₂,y₁,y₂⟩ := hx
  have l (u : ℝ) (i : ℤ) (h : u < i/R) : ⌊R*u⌋ ≤ i := by
    have H := (lt_div_iff₀ rp).mp h
    calc ⌊R*u⌋ ≤ ⌊(i:ℝ)⌋ := Int.floor_le_floor (by simpa only [mul_comm R u] using H.le)
         _ = i := Int.floor_intCast i
  have r (u : ℝ) (i : ℤ) (h : i/R < u) : i ≤ ⌈R*u⌉ := by
    have H := (div_lt_iff₀ rp).mp h
    calc i = ⌈(i:ℝ)⌉ := (Int.ceil_intCast i).symm
         _ ≤ _ := Int.ceil_le_ceil (by simpa only [mul_comm R u] using H.le)
  exact ⟨l _ _ x₁,r _ _ x₂,l _ _ y₁,r _ _ y₂⟩

#print axioms outer_corner_error
#print axioms outer_encloses
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
end


