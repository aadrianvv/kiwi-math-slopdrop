import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! S0006 analytic identities: exact maxima and strict separation for the
latitude density's exponential base and the transverse slice radius. -/
namespace KiwiLean.S0006

noncomputable def latitudeSq (u : ℝ) : ℝ :=
  (1-u)/(1-(3/5:ℝ)*u)^2

theorem latitude_peak_identity {u : ℝ} (_hu : 0 ≤ u) (hu' : u ≤ 1) :
    (25/24 : ℝ) - latitudeSq u =
      (3*u-1)^2 / (24*(1-(3/5:ℝ)*u)^2) := by
  have h : 0 < 1-(3/5:ℝ)*u := by linarith
  have halg (d : ℝ) (hd : d ≠ 0) :
      ((25/24 : ℝ)-(1-u)/d)*(24*d) = 25*d-24*(1-u) := by
    field_simp [hd]
  have hd : (1-(3/5:ℝ)*u)^2 ≠ 0 := by positivity
  unfold latitudeSq
  apply (eq_div_iff (show (24:ℝ)*(1-(3/5:ℝ)*u)^2 ≠ 0 by positivity)).2
  rw [halg _ hd]
  ring

theorem latitude_peak {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    latitudeSq u ≤ 25/24 := by
  have h := latitude_peak_identity hu hu'
  have := div_nonneg (sq_nonneg (3*u-1))
    (show 0 ≤ 24*(1-(3/5:ℝ)*u)^2 by positivity)
  linarith

theorem latitude_peak_eq {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    latitudeSq u = 25/24 ↔ u = 1/3 := by
  have hi := latitude_peak_identity hu hu'
  have hn : 0 < 1-(3/5:ℝ)*u := by linarith
  constructor
  · intro h
    have hz : (3*u-1)^2 / (24*(1-(3/5:ℝ)*u)^2) = 0 := by linarith
    have hz' : (3*u-1)^2 = 0 := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
    have hz'' : 3*u-1=0 := by
      rw [pow_two, mul_eq_zero] at hz'
      exact hz'.elim id id
    linarith
  · intro h
    rw [h]; norm_num [latitudeSq]

/-- The squared latitude base has a fixed gap on the two tails |t|≥2/3. -/
theorem latitude_tail_gap {u : ℝ} (hu : (4/9:ℝ) ≤ u) (hu' : u ≤ 1) :
    latitudeSq u ≤ 25/24 - 1/216 := by
  have hu0 : 0 ≤ u := by linarith
  have h := latitude_peak_identity hu0 hu'
  have hden : 0 < 24*(1-(3/5:ℝ)*u)^2 := by
    have : 0 < 1-(3/5:ℝ)*u := by linarith
    positivity
  have hden' : 24*(1-(3/5:ℝ)*u)^2 ≤ 24 := by
    have h1 : 0 ≤ 1-(3/5:ℝ)*u := by linarith
    have h2 : 1-(3/5:ℝ)*u ≤ 1 := by linarith
    nlinarith [mul_nonneg h1 (show 0 ≤ 1+(3/5:ℝ)*u by linarith),
      mul_nonneg (show 0 ≤ (3/5:ℝ)*u by positivity) (show 0 ≤ 2-(3/5:ℝ)*u by linarith)]
  have hnum : (1/9:ℝ) ≤ (3*u-1)^2 := by
    have ht : (1/3:ℝ) ≤ 3*u-1 := by linarith
    nlinarith [mul_nonneg (show 0 ≤ 3*u-1-1/3 by linarith) (show 0 ≤ 3*u-1+1/3 by linarith)]
  have hgap : (1/216:ℝ) ≤ (3*u-1)^2 / (24*(1-(3/5:ℝ)*u)^2) := by
    apply (le_div_iff₀ hden).2
    linarith
  linarith

noncomputable def sliceRadiusSq (z : ℝ) : ℝ :=
  (1+Real.sqrt (1+(12/5:ℝ)*z^2))/2-(2/5:ℝ)*z^2

theorem slice_peak_identity (z : ℝ) :
    (25/24 : ℝ) - sliceRadiusSq z =
      (Real.sqrt (1+(12/5:ℝ)*z^2)-3/2)^2/6 := by
  have hs : (Real.sqrt (1+(12/5:ℝ)*z^2))^2 = 1+(12/5:ℝ)*z^2 :=
    Real.sq_sqrt (by positivity)
  unfold sliceRadiusSq
  nlinarith

theorem slice_peak (z : ℝ) : sliceRadiusSq z ≤ 25/24 := by
  have h := slice_peak_identity z
  have := sq_nonneg (Real.sqrt (1+(12/5:ℝ)*z^2)-3/2)
  linarith

theorem slice_peak_eq (z : ℝ) : sliceRadiusSq z = 25/24 ↔ z^2 = 25/48 := by
  have h := slice_peak_identity z
  have hs : (Real.sqrt (1+(12/5:ℝ)*z^2))^2 = 1+(12/5:ℝ)*z^2 :=
    Real.sq_sqrt (by positivity)
  constructor
  · intro he
    have hz : (Real.sqrt (1+(12/5:ℝ)*z^2)-3/2)^2=0 := by linarith
    rw [pow_two, mul_eq_zero] at hz
    have hz' := hz.elim id id
    nlinarith
  · intro hz
    have hp : Real.sqrt (1+(12/5:ℝ)*z^2) = 3/2 := by
      nlinarith [Real.sqrt_nonneg (1+(12/5:ℝ)*z^2)]
    rw [hp] at h
    linarith

/-- Formula for the transverse slice, avoiding a differentiability argument.
The caller supplies the Euclidean squared norm of the transverse component. -/
theorem slice_iff (z q v : ℝ) (hq : 0 ≤ q) (_hv : 0 ≤ v) (hn : q^2 = z^2+v) :
    q^2-q-(3/5:ℝ)*z^2 ≤ 0 ↔ v ≤ sliceRadiusSq z := by
  have hs : (Real.sqrt (1+(12/5:ℝ)*z^2))^2 = 1+(12/5:ℝ)*z^2 :=
    Real.sq_sqrt (by positivity)
  have hp : 1 ≤ Real.sqrt (1+(12/5:ℝ)*z^2) := by
    nlinarith [Real.sqrt_nonneg (1+(12/5:ℝ)*z^2), sq_nonneg z]
  have hroot : 0 < (1+Real.sqrt (1+(12/5:ℝ)*z^2))/2 := by linarith
  have hfactor : q^2-q-(3/5:ℝ)*z^2 =
      (q-(1+Real.sqrt (1+(12/5:ℝ)*z^2))/2) *
      (q-(1-Real.sqrt (1+(12/5:ℝ)*z^2))/2) := by nlinarith
  have hbound : q^2-q-(3/5:ℝ)*z^2 ≤ 0 ↔ q ≤ (1+Real.sqrt (1+(12/5:ℝ)*z^2))/2 := by
    constructor
    · intro h
      by_contra! h'
      have hn' : 0 < q-(1-Real.sqrt (1+(12/5:ℝ)*z^2))/2 := by linarith
      nlinarith [mul_pos (show 0 < q-(1+Real.sqrt (1+(12/5:ℝ)*z^2))/2 by linarith) hn']
    · intro h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg
        (show q-(1+Real.sqrt (1+(12/5:ℝ)*z^2))/2 ≤ 0 by linarith)
        (show 0 ≤ q-(1-Real.sqrt (1+(12/5:ℝ)*z^2))/2 by linarith)]
  rw [hbound]
  unfold sliceRadiusSq
  constructor <;> intro h
  · have hs' : q^2 ≤ ((1+Real.sqrt (1+(12/5:ℝ)*z^2))/2)^2 := by
      exact pow_le_pow_left₀ hq h 2
    nlinarith
  · by_contra! h'
    have hs' : ((1+Real.sqrt (1+(12/5:ℝ)*z^2))/2)^2 < q^2 := by
      exact pow_lt_pow_left₀ h' hroot.le (by decide : 2 ≠ 0)
    nlinarith

end KiwiLean.S0006
