import KiwiLean.R411.PhaseJacobian

/-! # The shifted phase on a compact positive interval

The derivative multiplied by √x is strictly increasing, even if the
base phase is linear. Applying the mean value theorem between the
minimum and x therefore gives a strict sign off the minimum. -/

noncomputable section
namespace KiwiLean.R411.Oscillation
open Set Real

structure Phase (φ v : ℝ → ℝ) (p T a b : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ b
  hp : 0 < p
  ht : 0 ≤ T
  der : ∀ x ∈ Icc a b, HasDerivAt φ (v x) x
  mono : MonotoneOn v (Icc a b)
  low : ∀ x ∈ Icc a b, p ≤ v x

def angle (φ : ℝ → ℝ) (T x : ℝ) := φ x + T/x
def speed (v : ℝ → ℝ) (T x : ℝ) := v x - T/x^2
def rise (φ : ℝ → ℝ) (T u x : ℝ) := angle φ T x - angle φ T u

private theorem secant {f d : ℝ → ℝ} {a b x y : ℝ}
    (der : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (xy : x < y) :
    ∃ z ∈ Ioo x y, f y - f x = d z * (y-x) := by
  have H := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f d xy
    (fun t ht => (der t (H ht)).continuousAt.continuousWithinAt)
    (fun t ht => der t (H (Ioo_subset_Icc_self ht)))
  exact ⟨z,hz,((eq_div_iff (sub_pos.mpr xy).ne').mp h).symm⟩

namespace Phase
variable {φ v : ℝ → ℝ} {p T a b u : ℝ} (P : Phase φ v p T a b)
include P

theorem xp {x : ℝ} (hx : x ∈ Icc a b) : 0 < x := P.pos.trans_le hx.1

theorem derivative (x : ℝ) (hx : x ∈ Icc a b) :
    HasDerivAt (angle φ T) (speed v T x) x := by
  have h := (P.xp hx).ne'
  unfold angle speed
  convert (P.der x hx).add ((hasDerivAt_const x T).div (hasDerivAt_id' x) h) using 1
  ring

theorem tangent {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    φ x - φ y ≤ v x * (x-y) := by
  rcases lt_trichotomy x y with lt|rfl|gt
  · obtain ⟨z,hz,H⟩ := secant P.der hx hy lt
    have L := P.mono hx ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩ hz.1.le
    linarith only [H,mul_le_mul_of_nonneg_right L (sub_nonneg.mpr lt.le)]
  · simp
  · obtain ⟨z,hz,H⟩ := secant P.der hy hx gt
    rw [H]
    exact mul_le_mul_of_nonneg_right
      (P.mono ⟨hy.1.trans hz.1.le,hz.2.le.trans hx.2⟩ hx hz.2.le) (sub_nonneg.mpr gt.le)

theorem speed_inc : StrictMonoOn (fun x => √x * speed v T x) (Icc a b) := by
  have form {x : ℝ} (hx : x ∈ Icc a b) :
      √x * speed v T x = √x * v x - T/(x*√x) := by
    have xp := P.xp hx
    have h := sqrt_pos.mpr xp
    rw [speed,mul_sub]
    congr 1
    field_simp
    rw [sq_sqrt xp.le,mul_comm]
  intro x hx y hy xy
  simp only [form hx,form hy]
  have px := P.xp hx
  have py := P.xp hy
  have H := div_le_div_of_nonneg_left P.ht
    (by positivity : 0 < x * √x)
    (mul_le_mul xy.le (sqrt_le_sqrt xy.le) (sqrt_nonneg _) py.le)
  have G := (mul_lt_mul_of_pos_right (sqrt_lt_sqrt px.le xy) (P.hp.trans_le (P.low x hx))).trans_le
    (mul_le_mul_of_nonneg_left (P.mono hx hy xy.le) (sqrt_nonneg _))
  linarith only [H,G]

theorem down (hu : u ∈ Icc a b) (minim : ∀ y ∈ Icc a b, angle φ T u ≤ angle φ T y)
    {x : ℝ} (hx : x ∈ Ioo a u) : speed v T x < 0 := by
  have h : x ∈ Icc a b := ⟨hx.1.le,hx.2.le.trans hu.2⟩
  obtain ⟨z,hz,H⟩ := secant P.derivative h hu hx.2
  have sz : speed v T z ≤ 0 := nonpos_of_mul_nonpos_left
    (H.symm.trans_le (sub_nonpos.mpr (minim _ h))) (sub_pos.mpr hx.2)
  have f := P.speed_inc h ⟨h.1.trans hz.1.le,hz.2.le.trans hu.2⟩ hz.1
  exact neg_of_mul_neg_right (f.trans_le (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) sz))
    (sqrt_nonneg _)

theorem up (hu : u ∈ Icc a b) (minim : ∀ y ∈ Icc a b, angle φ T u ≤ angle φ T y)
    {x : ℝ} (hx : x ∈ Ioo u b) : 0 < speed v T x := by
  have h : x ∈ Icc a b := ⟨hu.1.trans hx.1.le,hx.2.le⟩
  obtain ⟨z,hz,H⟩ := secant P.derivative hu h hx.1
  have sz : 0 ≤ speed v T z := nonneg_of_mul_nonneg_left
    ((sub_nonneg.mpr (minim _ h)).trans_eq H) (sub_pos.mpr hx.1)
  have f := P.speed_inc ⟨hu.1.trans hz.1.le,hz.2.le.trans h.2⟩ h hz.2
  exact pos_of_mul_pos_right ((mul_nonneg (sqrt_nonneg _) sz).trans_lt f) (sqrt_nonneg _)


theorem shift_der (u : ℝ) (x : ℝ) (hx : x ∈ Icc a b) :
    HasDerivAt (rise φ T u) (speed v T x) x :=
  (P.derivative _ hx).sub_const _

theorem left (hu : u ∈ Icc a b) (minim : ∀ y ∈ Icc a b, angle φ T u ≤ angle φ T y) :
    Branch (rise φ T u) (speed v T) a u (rise φ T u a) := by
  have H := Icc_subset_Icc (le_refl a) hu.2
  have cont : ContinuousOn (rise φ T u) (Icc a u) :=
    fun x hx => (P.shift_der u x (H hx)).continuousAt.continuousWithinAt
  have anti : StrictAntiOn (rise φ T u) (Icc a u) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) cont ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(P.shift_der u _ (H (Ioo_subset_Icc_self hx))).deriv]
    exact P.down hu minim hx
  refine ⟨P.pos,hu.1,?_,anti.injOn.mono Ioo_subset_Icc_self,
    fun x hx => P.shift_der u x (H (Ioo_subset_Icc_self hx)),
    fun _ hx => (P.down hu minim hx).ne,?_⟩
  · rw [cont.image_Ioo_of_strictAntiOn hu.1 anti,show rise φ T u u = 0 by simp [rise]]
  intro x hx y hy le
  have hx' := Ioo_subset_Icc_self hx
  have hy' := Ioo_subset_Icc_self hy
  have ord : y ≤ x := le_of_not_gt fun lt => (anti hx' hy' lt).not_ge le
  rw [abs_of_neg (P.down hu minim hx),abs_of_neg (P.down hu minim hy),mul_neg,mul_neg]
  exact neg_le_neg (P.speed_inc.monotoneOn (H hy') (H hx') ord)

theorem right (hu : u ∈ Icc a b) (minim : ∀ y ∈ Icc a b, angle φ T u ≤ angle φ T y) :
    Branch (rise φ T u) (speed v T) u b (rise φ T u b) := by
  have H := Icc_subset_Icc hu.1 (le_refl b)
  have cont : ContinuousOn (rise φ T u) (Icc u b) :=
    fun x hx => (P.shift_der u x (H hx)).continuousAt.continuousWithinAt
  have inc : StrictMonoOn (rise φ T u) (Icc u b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cont ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(P.shift_der u _ (H (Ioo_subset_Icc_self hx))).deriv]
    exact P.up hu minim hx
  refine ⟨P.xp hu,hu.2,?_,inc.injOn.mono Ioo_subset_Icc_self,
    fun x hx => P.shift_der u x (H (Ioo_subset_Icc_self hx)),
    fun _ hx => (P.up hu minim hx).ne',?_⟩
  · rw [cont.image_Ioo_of_strictMonoOn hu.2 inc,show rise φ T u u = 0 by simp [rise]]
  intro x hx y hy le
  have hx' := Ioo_subset_Icc_self hx
  have hy' := Ioo_subset_Icc_self hy
  have ord : x ≤ y := le_of_not_gt fun lt => (inc hy' hx' lt).not_ge le
  rw [abs_of_pos (P.up hu minim hx),abs_of_pos (P.up hu minim hy)]
  exact P.speed_inc.monotoneOn (H hx') (H hy') ord

theorem local_bound (hu : u ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) (nz : speed v T x ≠ 0) :
    jac (speed v T) x * √(rise φ T u x) ≤ (√p + √T/x)⁻¹ := by
  apply jac_estimate (P.xp hx) P.ht P.hp (P.low x hx) nz
  apply tangent_sqrt (P.xp hx) (P.xp hu) P.ht (P.hp.le.trans (P.low x hx))
  unfold rise angle
  linarith only [P.tangent hx hu]

theorem equal_height {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (xy : x < y) (eq : rise φ T u x = rise φ T u y) : p*x*y ≤ T := by
  have L := mul_le_mul_of_nonneg_right (P.low x hx) (sub_nonneg.mpr xy.le)
  unfold rise angle at eq
  have R : p*(y-x) ≤ T/x - T/y := by linarith only [L,eq,P.tangent hx hy]
  have px := P.xp hx
  have py := P.xp hy
  field_simp at R
  linarith only [R]

#print axioms left
#print axioms right
#print axioms local_bound
#print axioms equal_height
end Phase
end KiwiLean.R411.Oscillation
