import KiwiLean.P5e.HeatPrice

/-! Dyadic tiles with closed endpoints for testing their affine
interpolants. Use half-open assignment only when locating a point. -/
namespace KiwiLean.P5e.Spatial
noncomputable section

structure Tile where
  lo : ℝ
  len : ℝ
  pos : 0 < len

def Short (f : ℝ → ℝ) := ∀ x y, |f x - f y| ≤ |x-y|

namespace Tile

def hi (I : Tile) := I.lo + I.len
def mid (I : Tile) := I.lo + I.len/2
def covers (I : Tile) (t : ℝ) := I.lo ≤ t ∧ t ≤ I.hi
def active (I : Tile) (S : Set ℝ) := ∃ t ∈ S, I.covers t
def child (I : Tile) (b : Bool) : Tile :=
  ⟨if b then I.mid else I.lo,I.len/2,half_pos I.pos⟩
def slope (I : Tile) (f : ℝ → ℝ) := (f I.hi - f I.lo)/I.len
def line (I : Tile) (f : ℝ → ℝ) (t : ℝ) := f I.lo + (t-I.lo)*I.slope f

variable {I : Tile} {t u : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

@[simp] theorem child_len (I : Tile) (b : Bool) : (I.child b).len = I.len/2 := rfl
@[simp] theorem lower_lo (I : Tile) : (I.child false).lo = I.lo := rfl
@[simp] theorem upper_lo (I : Tile) : (I.child true).lo = I.mid := rfl
@[simp] theorem lower_hi (I : Tile) : (I.child false).hi = I.mid := rfl
@[simp] theorem upper_hi (I : Tile) : (I.child true).hi = I.hi := by
  simp only [hi,child_len,upper_lo,mid]
  ring

theorem child_covers (I : Tile) (b : Bool) (ht : (I.child b).covers t) : I.covers t := by
  cases b <;> simp only [covers,lower_lo,upper_lo,child_len,mid,hi] at ht ⊢
  all_goals constructor <;> linarith [I.pos]

theorem choose_child (ht : I.covers t) : ∃ b, (I.child b).covers t := by
  rcases le_total t I.mid with h | h
  · exact ⟨false,ht.1,h⟩
  · exact ⟨true,h,by rw [upper_hi]; exact ht.2⟩

theorem child_active (I : Tile) (b : Bool) (h : (I.child b).active S) : I.active S := by
  obtain ⟨x,hx,ht⟩ := h
  exact ⟨x,hx,I.child_covers b ht⟩

theorem width (ht : I.covers t) (hu : I.covers u) : |t-u| ≤ I.len := by
  unfold covers hi at ht hu
  rw [abs_le]
  constructor <;> linarith

theorem slope_abs (I : Tile) (hf : Short f) : |I.slope f| ≤ 1 := by
  rw [slope,abs_div,abs_of_pos I.pos,div_le_iff₀ I.pos,one_mul]
  simpa only [hi,add_sub_cancel_left,abs_of_pos I.pos] using hf I.hi I.lo

theorem split_slope (I : Tile) (f : ℝ → ℝ) :
    (I.child false).slope f + (I.child true).slope f = 2*I.slope f := by
  simp only [slope,child_len,lower_hi,lower_lo,upper_hi,upper_lo]
  have := I.pos
  field_simp
  ring

theorem line_right (I : Tile) (f : ℝ → ℝ) (t : ℝ) :
    I.line f t = f I.hi + (t-I.hi)*I.slope f := by
  have he : I.len * I.slope f = f I.hi - f I.lo :=
    mul_div_cancel₀ _ I.pos.ne'
  unfold line
  unfold hi at *
  linarith only [he]

theorem line_inside (hf : Short f) (ht : I.covers t) :
    |f t - I.line f t| ≤ 2*I.len := by
  have hw := width ht (show I.covers I.lo from ⟨le_rfl,le_add_of_nonneg_right I.pos.le⟩)
  have he : |(t-I.lo)*I.slope f| ≤ I.len := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (I.slope_abs hf)).trans hw
  rw [line,← sub_sub]
  exact (abs_sub _ _).trans ((add_le_add ((hf t I.lo).trans hw) he).trans_eq (two_mul _).symm)

theorem line_diff (I : Tile) (b : Bool) (f : ℝ → ℝ) (t : ℝ) :
    (I.child b).line f t - I.line f t =
      (t - if b then I.hi else I.lo)*((I.child b).slope f-I.slope f) := by
  cases b
  · simp only [line,lower_lo,Bool.false_eq_true,↓reduceIte]
    ring
  · rw [line_right,line_right,upper_hi]
    simp only [↓reduceIte]
    ring

theorem child_error {η : ℝ} (b : Bool) (ht : (I.child b).covers t)
    (hs : |(I.child b).slope f-I.slope f| ≤ η) :
    |(I.child b).line f t - I.line f t| ≤ η*I.len/2 := by
  have hw : |t - if b then I.hi else I.lo| ≤ I.len/2 := by
    rw [← child_len I b]
    apply width ht
    cases b
    · exact ⟨le_rfl,show I.lo ≤ I.mid from le_add_of_nonneg_right (half_pos I.pos).le⟩
    · simp only [covers,upper_lo,child_len,↓reduceIte,mid,hi]
      constructor <;> linarith [I.pos]
  rw [line_diff,abs_mul]
  exact (mul_le_mul hw hs (abs_nonneg _) (half_pos I.pos).le).trans_eq (by ring)

end Tile
#print axioms Tile.child_error
end
end KiwiLean.P5e.Spatial