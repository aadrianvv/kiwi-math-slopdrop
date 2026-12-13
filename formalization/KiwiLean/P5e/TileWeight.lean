import KiwiLean.P5e.StableTile

/-! The depth-h leaf mass detects defects at *all* earlier levels by
an exact midpoint variance identity. Closed occupancy only overcounts. -/
namespace KiwiLean.P5e.Spatial.Tile
open scoped Classical
noncomputable section

def weight (I : Tile) (f : ℝ → ℝ) : ℝ := 2 - I.slope f ^ 2
def mass (S : Set ℝ) (f : ℝ → ℝ) : ℕ → Tile → ℝ
  | 0,I => if I.active S then I.weight f else 0
  | n+1,I => (mass S f n (I.child false) + mass S f n (I.child true))/2

def loss (δ : ℝ) (n : ℕ) : ℝ := (δ^2/8)/(2:ℝ)^n

variable {S : Set ℝ} {f : ℝ → ℝ} {δ : ℝ} {n : ℕ} {I : Tile}

theorem weight_min (I : Tile) (hf : Short f) : 1 ≤ I.weight f := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (I.slope_abs hf) 2
  rw [sq_abs] at hh
  unfold weight
  linarith

theorem weight_max (I : Tile) (f : ℝ → ℝ) : I.weight f ≤ 2 :=
  sub_le_self _ (sq_nonneg _)

theorem variance (I : Tile) (f : ℝ → ℝ) :
    (I.child false).weight f + (I.child true).weight f +
      ((I.child false).slope f - I.slope f)^2 +
      ((I.child true).slope f - I.slope f)^2 = 2*I.weight f := by
  unfold weight
  have he := congrArg (fun x ↦ I.slope f*x) (I.split_slope f)
  linarith only [he]

theorem mass_zero (hi : ¬ I.active S) (f : ℝ → ℝ) (n : ℕ) : mass S f n I = 0 := by
  induction n generalizing I with
  | zero => simp [mass,hi]
  | succ n ih =>
    rw [mass,ih (mt (I.child_active false) hi),ih (mt (I.child_active true) hi)]
    norm_num

theorem mass_nonneg (S : Set ℝ) (hf : Short f) (n : ℕ) (I : Tile) : 0 ≤ mass S f n I := by
  induction n generalizing I with
  | zero =>
    rw [mass]
    split
    · exact zero_le_one.trans (I.weight_min hf)
    · exact le_rfl
  | succ n ih =>
    rw [mass]
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem mass_le (S : Set ℝ) (hf : Short f) (n : ℕ) (I : Tile) :
    mass S f n I ≤ I.weight f := by
  induction n generalizing I with
  | zero =>
    rw [mass]
    split
    · exact le_rfl
    · exact zero_le_one.trans (I.weight_min hf)
  | succ n ih =>
    rw [mass]
    linarith only [ih (I.child false),ih (I.child true),I.variance f,
      sq_nonneg ((I.child false).slope f - I.slope f),
      sq_nonneg ((I.child true).slope f - I.slope f)]

theorem loss_pos (hd : 0 < δ) (n : ℕ) : 0 < loss δ n := by unfold loss; positivity

theorem loss_succ (δ : ℝ) (n : ℕ) : loss δ (n+1) = loss δ n / 2 := by
  rw [loss,loss,pow_succ]
  ring

theorem loss_le (δ : ℝ) (n : ℕ) : loss δ n ≤ δ^2/8 :=
  div_le_self (by positivity) (one_le_pow₀ (by norm_num))

theorem near_stable (hf : Short f) (hd : 0 < δ) (hu : δ ≤ 1)
    (hne : I.weight f < mass S f n I + loss δ n) :
    stable S f δ n I := by
  induction n generalizing I with
  | zero =>
    rw [stable]
    by_contra h
    rw [mass_zero h] at hne
    nlinarith [I.weight_min hf,loss_le δ 0]
  | succ n ih =>
    rw [mass,loss_succ] at hne
    have h₀ := mass_le S hf n (I.child false)
    have h₁ := mass_le S hf n (I.child true)
    have q₀ := sq_nonneg ((I.child false).slope f - I.slope f)
    have q₁ := sq_nonneg ((I.child true).slope f - I.slope f)
    have he := I.variance f
    rw [stable]
    constructor
    · by_contra h
      rw [mass_zero (mt (I.child_active false) h),mass_zero (mt (I.child_active true) h)] at hne
      nlinarith [I.weight_min hf,loss_le δ n]
    intro b
    constructor
    · apply ih
      cases b <;> linarith only [hne,h₀,h₁,q₀,q₁,he]
    · have hq : ((I.child b).slope f - I.slope f)^2 < δ^2/8 := by
        cases b <;> linarith only [hne,h₀,h₁,q₀,q₁,he,loss_le δ n]
      apply le_of_sq_le_sq _ (half_pos hd).le
      rw [sq_abs]
      linarith only [hq,sq_nonneg δ]

#print axioms near_stable
end
end KiwiLean.P5e.Spatial.Tile