import KiwiLean.R007.TwinTransfer

/-! # Dominance itself bounds the two slopes separately

The two slopes add up to a difference of within-partition slopes. At
the last low cut, a negative slope can only be as large as the low
charge fluctuation. This avoids separate centering at unequal sides.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Twin
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {n m H : ℕ} {a R : ℝ}

def score (u : atArea n) (k : ℕ) :=
  (((k*u.val.d+cappedMass k u.val.counts.1 : ℕ):ℝ) / temperature n)

def rise (u : atArea n) (m : ℕ) := score u (m+1) - score u m

def rows (m : ℕ) (u v : atArea n) :=
  ((lowWings m v.val).1,(lowWings m u.val).1)

theorem score_eq (u : atArea n) {k : ℕ} (hk : k ≤ m) :
    score u k = (cappedMass k (lowWings m u.val).1:ℝ) / temperature n + k * rise u m := by
  have he := congrArg (Nat.cast (R:=ℝ)) (low_cap u.val hk)
  unfold rise score
  push_cast at he ⊢
  field_simp [(temperature_pos n).ne']
  linear_combination -he

theorem flip_rise (u : atArea n) :
    slope u m = rise (flipAt n u) m - rise u m := by
  change (((cappedMass (m+1) u.val.counts.2:ℝ)-cappedMass (m+1) u.val.counts.1)/temperature n -
    ((cappedMass m u.val.counts.2:ℝ)-cappedMass m u.val.counts.1)/temperature n) = _
  unfold rise score
  simp only [show (flipAt n u).val.counts.1 = u.val.counts.2 from rfl,
    show (flipAt n u).val.d = u.val.d from rfl,Nat.cast_add]
  ring!

theorem score_rows {u v : atArea n} (hu : m ≤ u.val.d) (hv : m ≤ v.val.d)
    (h : codeDominates (u,v)) {k : ℕ} (hk : k ≤ m) :
    0 ≤ lowGap (temperature n) (rows m u v) k + k*(rise u m-rise v m) ∧
    0 ≤ lowGap (temperature n) (rows m (flipAt n v) (flipAt n u)) k +
        k*(rise (flipAt n v) m-rise (flipAt n u) m) := by
  have he : u.val.area = v.val.area := Eq.trans u.property (Eq.symm v.property)
  have hc := (pair_array_comparison _ _ he).mp h
  have hx := hk.trans hu
  have hy := hk.trans hv
  have hxy := hx.trans (le_max_left u.val.d v.val.d)
  have ha := hc.1 k hxy
  have hb := hc.2 k hxy
  simp only [DurfeeCode.rowTest,DurfeeCode.colTest,ite_eq_left hx,ite_eq_left hy] at ha hb
  have he' : score v k ≤ score u k :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (temperature_pos n).le
  have he'' : score (flipAt n u) k ≤ score (flipAt n v) k :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (temperature_pos n).le
  rw [score_eq _ hk,score_eq _ hk] at he' he''
  unfold lowGap rows
  rw [sub_div,sub_div]
  constructor <;> linarith

theorem gap_end {u v : atArea n} (hm : 0 < m)
    (hu : |dev (temperature_pos n) (lowWings m u.val).1| ≤ R)
    (hv : |dev (temperature_pos n) (lowWings m v.val).1| ≤ R) :
    lowGap (temperature n) (rows m u v) m ≤ √(m:ℝ)*(2*R) := by
  have he (z : Fin m → ℕ) : cappedMass m z = arrayMass z := by
    apply sum_congr rfl
    intro i _
    rw [min_eq_right i.isLt]
  rw [lowGap,he,he,dev_change (temperature_pos n) hm,div_le_iff₀ (temperature_pos n)]
  unfold rows
  have h : dev (temperature_pos n) (lowWings m u.val).1 -
      dev (temperature_pos n) (lowWings m v.val).1 ≤ 2*R := by
    linarith only [abs_le.mp hu,abs_le.mp hv]
  exact (mul_le_mul_of_nonneg_left h
    (mul_nonneg (temperature_pos n).le (sqrt_nonneg _))).trans_eq (by ring)

theorem pass {g : ℕ → ℝ} {b : ℝ} (hh : H ≤ m) (ha : 0 ≤ a)
    (hb : b ≤ cost*a) (hg : ∀ k ≤ m, 0 ≤ g k + (k:ℝ)*b) :
    ∀ k ≤ H, -(cost*a*√(H:ℝ))*√(k:ℝ) ≤ g k := by
  intro k hk
  have hi : (k:ℝ)*b ≤ cost*a*√(H:ℝ)*√(k:ℝ) := by
    apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr hk))
        (mul_nonneg cost_pos.le ha)) (sqrt_nonneg _))
    rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _),mul_comm]
  linarith [hg k (hk.trans hh)]

theorem success_of_dominance (hm : 0 < m) (hh : H ≤ m) (ha : 0 ≤ a)
    (hr : 2*R ≤ cost*(a/4)*√(m:ℝ))
    {u v : atArea n} (hu : m ≤ u.val.d) (hv : m ≤ v.val.d) (h : codeDominates (u,v))
    (tu : lowWings m u.val ∈ typical (temperature_pos n) m R)
    (tv : lowWings m v.val ∈ typical (temperature_pos n) m R)
    (su : slope (flipAt n u) m ≤ cost*(a/4)) (sv : slope v m ≤ cost*(a/4)) :
    success (lowSurvival (temperature n) m H (cost*a*√(H:ℝ))) (lowWings m u.val) (lowWings m v.val) := by
  have he := score_rows hu hv h (le_refl m)
  have h1 := gap_end (u:=u) (v:=v) hm tu.1 tv.1
  have h2 := gap_end (u:=flipAt n v) (v:=flipAt n u) hm tv.2 tu.2
  have hr' := mul_le_mul_of_nonneg_left hr (sqrt_nonneg (m:ℝ))
  rw [mul_comm (cost*_ : ℝ) (√(m:ℝ)),←mul_assoc (√(m:ℝ)) (√(m:ℝ)),mul_self_sqrt (Nat.cast_nonneg _)] at hr'
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h3 : -(cost*(a/4)) ≤ rise u m-rise v m := by
    apply le_of_mul_le_mul_left _ hm'
    linarith only [he.1,h1,hr']
  have h4 : -(cost*(a/4)) ≤ rise (flipAt n v) m-rise (flipAt n u) m := by
    apply le_of_mul_le_mul_left _ hm'
    linarith only [he.2,h2,hr']
  rw [flip_rise] at su sv
  change rise u m - rise (flipAt n u) m ≤ _ at su
  have hp := mul_nonneg cost_pos.le ha
  exact ⟨pass hh ha (by linarith : rise u m-rise v m ≤ cost*a)
      (fun _ hk => (score_rows hu hv h hk).1),
    pass hh ha (by linarith : rise (flipAt n v) m-rise (flipAt n u) m ≤ cost*a)
      (fun _ hk => (score_rows hu hv h hk).2)⟩

#print axioms success_of_dominance
end KiwiLean.R007.Switch.Low.Twin
