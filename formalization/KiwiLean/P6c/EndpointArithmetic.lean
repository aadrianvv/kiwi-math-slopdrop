import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! No rational tie in the Fishburn–Trotter endpoint comparison.
Reduction modulo the reduced denominator is enough; no real root isolation
or finite enumeration is involved. -/
namespace KiwiLean.P6c

theorem endpoint_equation_no_rational_root (r : ℕ) (hr : 2 ≤ r) (x : ℚ)
    (hx : 0 < x) (hxr : x < 1 / (r:ℚ)) :
    (1 - ((r-1:ℕ):ℚ)*x) * (1-x)^r ≠ 1-(r:ℚ)*x := by
  intro he
  let p := x.num.natAbs
  let q := x.den
  let a := r-1
  have hq : 0 < q := x.den_pos
  have hqQ : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hrQ : (0:ℚ) < r := by exact_mod_cast (show 0<r by omega)
  have hr0 : r ≠ 0 := by omega
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  have hp : 0 < p := Int.natAbs_pos.mpr hnum.ne'
  have hpZ : (p:ℤ) = x.num := Int.natAbs_of_nonneg hnum.le
  have hpQ : (p:ℚ) = (x.num:ℚ) := by exact_mod_cast hpZ
  have hX : (p:ℚ)/(q:ℚ) = x := by rw [hpQ]; exact x.num_div_den
  have hLt : p*r < q := by
    have H := hxr
    rw [← hX,div_lt_div_iff₀ (Nat.cast_pos.mpr hq) hrQ,one_mul] at H
    exact_mod_cast H
  have hQr : r < q := (Nat.le_mul_of_pos_left _ hp).trans_lt hLt
  have h₁ : 1 - (a:ℚ)*x = ((q:ℚ)-(a:ℚ)*(p:ℚ))/(q:ℚ) := by
    rw [← hX]
    field_simp
  have h₂ : 1-x = ((q:ℚ)-(p:ℚ))/(q:ℚ) := by
    rw [← hX]
    field_simp
  have h₃ : 1-(r:ℚ)*x = ((q:ℚ)-(r:ℚ)*(p:ℚ))/(q:ℚ) := by
    rw [← hX]
    field_simp
  change (1-(a:ℚ)*x)*(1-x)^r = 1-(r:ℚ)*x at he
  rw [h₁,h₂,h₃,div_pow,div_mul_div_comm] at he
  have hm := (div_eq_div_iff (mul_ne_zero hqQ (pow_ne_zero _ hqQ)) hqQ).mp he
  have hInt : ((q:ℤ)-(a:ℤ)*(p:ℤ))*((q:ℤ)-(p:ℤ))^r =
      ((q:ℤ)-(r:ℤ)*(p:ℤ))*(q:ℤ)^r := by
    have hQ : ((q:ℚ)-(a:ℚ)*(p:ℚ))*((q:ℚ)-(p:ℚ))^r =
        ((q:ℚ)-(r:ℚ)*(p:ℚ))*(q:ℚ)^r := by
      apply mul_right_cancel₀ hqQ
      calc
        _ = ((q:ℚ)-(r:ℚ)*(p:ℚ))*((q:ℚ)*(q:ℚ)^r) := hm
        _ = _ := by ring
    exact_mod_cast hQ
  let R := ZMod q
  have hq0 : (q:R) = 0 := (ZMod.natCast_eq_zero_iff q q).mpr dvd_rfl
  have hpU : IsUnit (p:R) := (ZMod.isUnit_iff_coprime p q).mpr x.reduced
  have hRed := congrArg (Int.castRingHom R) hInt
  simp only [map_mul,map_sub,map_pow,map_natCast,hq0,zero_sub,zero_pow hr0,mul_zero] at hRed
  have hu : IsUnit ((p:R)*(-(p:R))^r) := hpU.mul ((by simpa using hpU : IsUnit (-(p:R))).pow r)
  obtain ⟨u,hu⟩ := hu
  have hzero : (a:R) = 0 := by
    rw [← neg_mul,mul_assoc,← hu,mul_comm,Units.mul_right_eq_zero,neg_eq_zero] at hRed
    exact hRed
  have hd := (ZMod.natCast_eq_zero_iff a q).mp hzero
  have ha : 0 < a := by dsimp [a]; omega
  have hQa := Nat.le_of_dvd ha hd
  dsimp [a] at hQa
  omega

/-- The two surviving rational endpoint values are distinct. -/
theorem rational_endpoint_no_tie (r : ℕ) (hr : 2 ≤ r) (D : ℚ)
    (hD : 0 < D) (hD' : D < 1) :
    1 + D / ((r:ℚ)*(1-D)) ≠ (1-D/(r:ℚ))⁻¹ ^ r := by
  intro he
  let x := D/(r:ℚ)
  have hrQ : (0:ℚ) < r := by exact_mod_cast (show 0<r by omega)
  have hx : 0 < x := div_pos hD hrQ
  have hx' : x < 1/(r:ℚ) := div_lt_div_of_pos_right hD' hrQ
  have hDx : D = (r:ℚ)*x := by dsimp [x]; field_simp
  have h1x : 0 < 1-x := by
    have H : (1:ℚ)/(r:ℚ) ≤ 1 := (div_le_one hrQ).mpr (by exact_mod_cast (show 1≤r by omega))
    exact sub_pos.mpr (hx'.trans_le H)
  have hD1 : (1:ℚ)-D ≠ 0 := (sub_pos.mpr hD').ne'
  have hA : 1 + D/((r:ℚ)*(1-D)) = (1-((r-1:ℕ):ℚ)*x)/(1-D) := by
    rw [Nat.cast_sub (show 1≤r by omega),Nat.cast_one]
    rw [div_mul_eq_div_div]
    change 1 + x/(1-D) = _
    apply (eq_div_iff hD1).mpr
    rw [add_mul,one_mul,div_mul_cancel₀ _ hD1,hDx]
    ring
  have H := endpoint_equation_no_rational_root r hr x hx hx'
  apply H
  rw [hA] at he
  change (1-((r-1:ℕ):ℚ)*x)/(1-D) = (1-x)⁻¹ ^ r at he
  rw [inv_pow,← one_div] at he
  have H' := (div_eq_div_iff hD1 (pow_ne_zero r h1x.ne')).mp he
  rw [one_mul,hDx] at H'
  exact H'

#print axioms rational_endpoint_no_tie
end KiwiLean.P6c
