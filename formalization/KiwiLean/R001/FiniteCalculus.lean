import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! Primitive discrete integration for Sam–Woods' signed-pyramid argument.
A falling-factorial term supported on a residue class has an explicit
quasi-polynomial partial sum. The highest coefficient is constant. -/
namespace KiwiLean.R001
open Finset Polynomial
noncomputable section

private theorem sum_falling_factorials (e n : ℕ) :
    (∑ j ∈ range n, (descPochhammer ℚ e).eval (j:ℚ)) =
      (descPochhammer ℚ (e+1)).eval (n:ℚ) / (e+1:ℕ) := by
  induction n with
  | zero =>
    simp [descPochhammer_eval_eq_descFactorial]
  | succ n ih =>
    rw [sum_range_succ,ih]
    conv_lhs =>
      arg 1
      arg 1
      rw [descPochhammer_succ_right,eval_mul,eval_sub,eval_X,eval_natCast]
    conv_rhs =>
      arg 1
      rw [descPochhammer_succ_left,eval_mul,eval_X,eval_comp,eval_sub,eval_X,eval_one]
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    field_simp
    ring

private def sliceSlope (slope : ℚ) (s : ℕ) := slope/s

def slicePhase (slope : ℚ) (s r : ℕ) (n : ℤ) := Int.fract ((slope*n-r)/s)

def slicePrefixLength (slope : ℚ) (s r : ℕ) (n : ℕ) :=
  (⌊((slope*(n:ℚ)-r)/s)⌋+1).toNat

/-- The arithmetic progression cutoff is exact, including the empty
residue class below a short initial interval. -/
theorem mem_slicePrefixLength (slope : ℚ) (hslope : 0 ≤ slope) (s r n q : ℕ) (hr : r < s) :
    q ∈ range (slicePrefixLength slope s r n) ↔ (s:ℚ)*q+r ≤ slope*n := by
  have hs : (0:ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  have hlo : -(1:ℚ) ≤ (slope*(n:ℚ)-r)/s := by
    apply (le_div_iff₀ hs).mpr
    have hrs : (r:ℚ) ≤ s := by exact_mod_cast hr.le
    linarith [mul_nonneg hslope (Nat.cast_nonneg (α := ℚ) n)]
  have he : 0 ≤ ⌊(slope*(n:ℚ)-r)/s⌋ + 1 := by
    have hh := Int.le_floor.mpr (show (((-1:ℤ):ℚ)) ≤ _ from by simpa using hlo)
    omega
  rw [mem_range,slicePrefixLength]
  have hI : q < (⌊(slope*(n:ℚ)-r)/s⌋+1).toNat ↔
      (q:ℤ) ≤ ⌊(slope*(n:ℚ)-r)/s⌋ := by omega
  rw [hI,Int.le_floor,le_div_iff₀ hs,Int.cast_natCast]
  rw [mul_comm (q:ℚ) (s:ℚ)]
  constructor <;> intro h <;> linarith only [h]

/-- For inputs n ≥ 0 this is the exact sum over q ≥ 0 with s*q+r ≤ slope*n.
Its coefficients are well-defined for all integer residues. -/
def slicePrefixPolynomial (slope : ℚ) (s r e : ℕ) (n : ℤ) : ℚ[X] :=
  C ((e+1:ℕ):ℚ)⁻¹ * (descPochhammer ℚ (e+1)).comp
    (C (sliceSlope slope s) * X + C (1 - (r:ℚ)/s - slicePhase slope s r n))

theorem slicePrefixPolynomial_eval (slope : ℚ) (hslope : 0 ≤ slope) (s r e n : ℕ) (hr : r < s) :
    (slicePrefixPolynomial slope s r e n).eval (n:ℚ) =
      ∑ q ∈ range (slicePrefixLength slope s r n), (descPochhammer ℚ e).eval (q:ℚ) := by
  have hs : (0:ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  have hlo : -(1:ℚ) ≤ (slope*(n:ℚ)-r)/s := by
    apply (le_div_iff₀ hs).mpr
    have hrs : (r:ℚ) ≤ s := by exact_mod_cast hr.le
    linarith [mul_nonneg hslope (Nat.cast_nonneg (α := ℚ) n)]
  have he : 0 ≤ ⌊(slope*(n:ℚ)-r)/s⌋ + 1 := by
    have hh := Int.le_floor.mpr (show (((-1:ℤ):ℚ)) ≤ _ from by simpa using hlo)
    omega
  have hn : (slicePrefixLength slope s r n : ℚ) =
      sliceSlope slope s * (n:ℚ) + (1 - (r:ℚ)/s - slicePhase slope s r n) := by
    unfold slicePrefixLength sliceSlope slicePhase Int.fract
    rw [← Int.cast_natCast,Int.toNat_of_nonneg he,Int.cast_add,Int.cast_one,Int.cast_natCast]
    ring
  rw [sum_falling_factorials,hn]
  simp only [slicePrefixPolynomial,eval_mul,eval_C,eval_comp,eval_add,eval_X,div_eq_mul_inv]
  ring

/-- Every coefficient inherits shifts for which slope*t/s is an integer. -/
theorem slicePrefixPolynomial_periodic (slope : ℚ) (s r e : ℕ) (t : ℤ)
    (ht : ∃ v : ℤ, slope*t/(s:ℚ) = (v:ℚ)) :
    Function.Periodic (slicePrefixPolynomial slope s r e) t := by
  obtain ⟨v,hv⟩ := ht
  intro n
  have he : slicePhase slope s r (n+t) = slicePhase slope s r n := by
    unfold slicePhase
    rw [Int.cast_add,show (slope*((n:ℚ)+t)-r)/s = (slope*(n:ℚ)-r)/s + slope*t/s by ring, hv,
      Int.fract_add_intCast]
  rw [slicePrefixPolynomial,slicePrefixPolynomial,he]

/-- The rise in degree is one, with a top coefficient independent of the
residue. This is the degree cutoff used by finite calculus. -/
theorem slicePrefixPolynomial_top (slope : ℚ) (hslope : 0 < slope) (s r e : ℕ) (hs : 0 < s) (n : ℤ) :
    (slicePrefixPolynomial slope s r e n).natDegree = e+1 ∧
    (slicePrefixPolynomial slope s r e n).coeff (e+1) =
      (slope/(s:ℚ))^(e+1) / (e+1:ℕ) := by
  have hs' : (0:ℚ) < s := by exact_mod_cast hs
  have hsl : sliceSlope slope s ≠ 0 := (div_pos hslope hs').ne'
  let Q : ℚ[X] := C (sliceSlope slope s) * X + C (1 - (r:ℚ)/s - slicePhase slope s r n)
  have hQ : Q.natDegree = 1 := natDegree_linear hsl
  have hD : (slicePrefixPolynomial slope s r e n).natDegree = e+1 := by
    change (C ((e+1:ℕ):ℚ)⁻¹ * (descPochhammer ℚ (e+1)).comp Q).natDegree = _
    rw [natDegree_C_mul (by positivity : (((e+1:ℕ):ℚ)⁻¹) ≠ 0),natDegree_comp,
      descPochhammer_natDegree,hQ,mul_one]
  refine ⟨hD,?_⟩
  rw [show (slicePrefixPolynomial slope s r e n).coeff (e+1) =
    (slicePrefixPolynomial slope s r e n).leadingCoeff by rw [leadingCoeff,hD]]
  change (C ((e+1:ℕ):ℚ)⁻¹ * (descPochhammer ℚ (e+1)).comp Q).leadingCoeff = _
  rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp (by rw [hQ]; decide),
    (monic_descPochhammer ℚ _).leadingCoeff,descPochhammer_natDegree,leadingCoeff_linear hsl,one_mul]
  simp [sliceSlope,div_eq_mul_inv,mul_comm]

private def fallingLinear (a b : ℚ) (e : ℕ) : ℚ[X] :=
  (descPochhammer ℚ e).comp (C a * X + C b)

private theorem fallingLinear_top (a b : ℚ) (ha : a ≠ 0) (e : ℕ) :
    (fallingLinear a b e).coeff e = a^e := by
  let L : ℚ[X] := C a*X+C b
  have hd : (fallingLinear a b e).natDegree = e := by
    change ((descPochhammer ℚ e).comp L).natDegree = _
    rw [natDegree_comp,descPochhammer_natDegree,natDegree_linear ha,mul_one]
  rw [show (fallingLinear a b e).coeff e = (fallingLinear a b e).leadingCoeff by rw [leadingCoeff,hd]]
  change ((descPochhammer ℚ e).comp L).leadingCoeff = _
  rw [leadingCoeff_comp (by rw [show L.natDegree = 1 from natDegree_linear ha]; decide),
    (monic_descPochhammer ℚ _).leadingCoeff,descPochhammer_natDegree,leadingCoeff_linear ha,one_mul]

private theorem fallingLinear_succ (a b : ℚ) (e : ℕ) :
    fallingLinear a b (e+1) = fallingLinear a b e * (C a * X + C (b-e)) := by
  simp only [fallingLinear,descPochhammer_succ_right,mul_comp,sub_comp,X_comp,natCast_comp]
  congr 1
  rw [← C_eq_natCast,C_sub]
  ring

private theorem coeff_mul_linear_succ (P : ℚ[X]) (a b : ℚ) (i : ℕ) :
    (P * (C a * X + C b)).coeff (i+1) = a * P.coeff i + b * P.coeff (i+1) := by
  rw [mul_add,← mul_assoc,coeff_add,coeff_mul_X,coeff_mul_C,coeff_mul_C]
  ring

private theorem fallingLinear_second_difference (a b c : ℚ) (ha : a ≠ 0) (e : ℕ) :
    (fallingLinear a b (e+1)).coeff e - (fallingLinear a c (e+1)).coeff e =
      (e+1:ℕ)*a^e*(b-c) := by
  induction e with
  | zero => simp [fallingLinear,coeff_add]
  | succ e ih =>
    rw [fallingLinear_succ a b (e+1),fallingLinear_succ a c (e+1),
      coeff_mul_linear_succ,coeff_mul_linear_succ,
      fallingLinear_top a b ha (e+1),fallingLinear_top a c ha (e+1)]
    push_cast at ih ⊢
    calc
      _ = a * ((fallingLinear a b (e+1)).coeff e - (fallingLinear a c (e+1)).coeff e) +
          (b-c)*a^(e+1) := by ring
      _ = _ := by rw [ih,pow_succ]; ring

/-- At the next-to-leading degree, the phase correction is exactly the
difference of fractional parts times the appropriate slope power. -/
theorem slicePrefixPolynomial_second_difference (slope : ℚ) (hslope : 0 < slope)
    (s r e : ℕ) (hs : 0 < s) (n n₀ : ℤ) :
    (slicePrefixPolynomial slope s r e n).coeff e - (slicePrefixPolynomial slope s r e n₀).coeff e =
      (slope/(s:ℚ))^e * (slicePhase slope s r n₀ - slicePhase slope s r n) := by
  have hs' : (0:ℚ) < s := by exact_mod_cast hs
  have ha : sliceSlope slope s ≠ 0 := (div_pos hslope hs').ne'
  let a := sliceSlope slope s
  let b := 1 - (r:ℚ)/s - slicePhase slope s r n
  let c := 1 - (r:ℚ)/s - slicePhase slope s r n₀
  change (C ((e+1:ℕ):ℚ)⁻¹ * fallingLinear a b (e+1)).coeff e -
    (C ((e+1:ℕ):ℚ)⁻¹ * fallingLinear a c (e+1)).coeff e = _
  rw [coeff_C_mul,coeff_C_mul,← mul_sub,fallingLinear_second_difference a b c ha e]
  have hE : (((e+1:ℕ):ℚ)) ≠ 0 := by positivity
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ hE,one_mul]
  change a^e*(b-c) = a^e*_
  dsimp only [b,c]
  ring

/-- Descending factorials form a filtered basis of rational polynomials. -/
theorem falling_factorial_expansion (P : ℚ[X]) (k : ℕ) (hk : P.natDegree ≤ k) :
    ∃ w : ℕ → ℚ,
      P = ∑ e ∈ range (k+1), C (w e) * descPochhammer ℚ e := by
  induction k generalizing P with
  | zero =>
    exact ⟨fun _ ↦ P.coeff 0,by simpa using eq_C_of_natDegree_le_zero hk⟩
  | succ k ih =>
    let a := P.coeff (k+1)
    let Q := P - C a * descPochhammer ℚ (k+1)
    have hQ : Q.natDegree ≤ k := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      change (P - C a * descPochhammer ℚ (k+1)).coeff j = 0
      rw [coeff_sub,coeff_C_mul]
      by_cases hj' : j = k+1
      · subst j
        have hB : (descPochhammer ℚ (k+1)).coeff (k+1) = 1 := by
          have h := (monic_descPochhammer ℚ (k+1)).leadingCoeff
          simpa only [leadingCoeff,descPochhammer_natDegree] using h
        simp [hB,a]
      · have hPj := coeff_eq_zero_of_natDegree_lt (p := P) (show P.natDegree < j by omega)
        have hBj : (descPochhammer ℚ (k+1)).coeff j = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; omega)
        simp [hPj,hBj]
    obtain ⟨w,hw⟩ := ih Q hQ
    refine ⟨fun e ↦ if e=k+1 then a else w e,?_⟩
    rw [sum_range_succ]
    have eq : ∑ e ∈ range (k+1), C (if e = k+1 then a else w e) * descPochhammer ℚ e =
        ∑ e ∈ range (k+1), C (w e) * descPochhammer ℚ e := by
      apply sum_congr rfl
      intro e he
      simp only [ite_eq_right (mem_range.mp he).ne]
    rw [eq,← hw]
    simp [Q]

/-- Integrating an arbitrary polynomial on one residue class yields a
periodic polynomial. Its top degree and leading coefficient are tracked
even when the nominal top coefficient of the input vanishes. -/
theorem one_residue_finite_calculus_with_phase (slope : ℚ) (hslope : 0 < slope)
    (s r d : ℕ) (hr : r < s) (P : ℚ[X]) (hP : P.natDegree ≤ d) :
    ∃ E : ℤ → ℚ[X],
      (∀ k : ℕ, (E k).eval (k:ℚ) =
        ∑ j ∈ range (slicePrefixLength slope s r k), P.eval (j:ℚ)) ∧
      (∀ t : ℤ, (∃ z : ℤ, slope*t/(s:ℚ) = (z:ℚ)) → Function.Periodic E t) ∧
      (∀ k : ℤ, (E k).natDegree ≤ d+1 ∧ (E k).coeff (d+1) =
        P.coeff d * ((slope/(s:ℚ))^(d+1)/(d+1:ℕ))) ∧
      (∀ k k₀ : ℤ, (E k).coeff d - (E k₀).coeff d =
        P.coeff d * (slope/(s:ℚ))^d *
          (slicePhase slope s r k₀ - slicePhase slope s r k)) := by
  obtain ⟨w,hw⟩ := falling_factorial_expansion P d hP
  let E (k : ℤ) := ∑ e ∈ range (d+1), C (w e) * slicePrefixPolynomial slope s r e k
  have hW : P.coeff d = w d := by
    rw [hw,finsetSum_coeff,Finset.sum_eq_single d]
    · rw [coeff_C_mul]
      have hB : (descPochhammer ℚ d).coeff d = 1 := by
        simpa only [leadingCoeff,descPochhammer_natDegree] using (monic_descPochhammer ℚ d).leadingCoeff
      rw [hB,mul_one]
    · intro e he hne
      have hed : e < d := by have := mem_range.mp he; omega
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree]),mul_zero]
    · intro hh
      exact False.elim (hh (mem_range.mpr (by omega)))
  refine ⟨E,?_,?_,?_,?_⟩
  · intro k
    simp only [E,eval_finsetSum,eval_mul,eval_C,slicePrefixPolynomial_eval slope hslope.le _ _ _ _ hr]
    conv_rhs => rw [hw]
    simp only [eval_finsetSum,eval_mul,eval_C,Finset.mul_sum]
    rw [sum_comm]
  · intro t ht k
    unfold E
    apply sum_congr rfl
    intro e _
    rw [slicePrefixPolynomial_periodic slope s r e t ht k]
  · intro k
    have hs : 0 < s := by omega
    have deg (e : ℕ) : (slicePrefixPolynomial slope s r e k).natDegree = e+1 :=
      (slicePrefixPolynomial_top slope hslope s r e hs k).1
    constructor
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rw [show (E k).coeff n = _ from finsetSum_coeff ..]
      apply sum_eq_zero
      intro e he
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [deg]; have := mem_range.mp he; omega),mul_zero]
    · rw [show (E k).coeff (d+1) = _ from finsetSum_coeff ..,Finset.sum_eq_single d]
      · rw [hW,coeff_C_mul,(slicePrefixPolynomial_top slope hslope s r d hs k).2]
      · intro e he hne
        rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [deg]; have := mem_range.mp he; omega),mul_zero]
      · intro hh
        exact False.elim (hh (mem_range.mpr (by omega)))

  · intro k k₀
    have hs : 0 < s := by omega
    rw [show (E k).coeff d = _ from finsetSum_coeff ..,
      show (E k₀).coeff d = _ from finsetSum_coeff ..,← sum_sub_distrib,Finset.sum_eq_single d]
    · rw [coeff_C_mul,coeff_C_mul,← mul_sub,slicePrefixPolynomial_second_difference slope hslope s r d hs,
        hW]
      ring
    · intro e he hne
      have hh := mem_range.mp he
      simp only [coeff_C_mul]
      by_cases hde : e+1 = d
      · rw [← hde,(slicePrefixPolynomial_top slope hslope s r e hs k).2,
          (slicePrefixPolynomial_top slope hslope s r e hs k₀).2,sub_self]
      · have hd : e+1 < d := by omega
        rw [coeff_eq_zero_of_natDegree_lt (by rwa [(slicePrefixPolynomial_top slope hslope s r e hs k).1]),
          coeff_eq_zero_of_natDegree_lt (by rwa [(slicePrefixPolynomial_top slope hslope s r e hs k₀).1]),
          mul_zero,sub_self]
    · intro hh
      exact False.elim (hh (mem_range.mpr (by omega)))

/-- The degree-tracking projection of the same residue calculation. -/
theorem one_residue_finite_calculus (slope : ℚ) (hslope : 0 < slope)
    (s r d : ℕ) (hr : r < s) (P : ℚ[X]) (hP : P.natDegree ≤ d) :
    ∃ E : ℤ → ℚ[X],
      (∀ k : ℕ, (E k).eval (k:ℚ) =
        ∑ j ∈ range (slicePrefixLength slope s r k), P.eval (j:ℚ)) ∧
      (∀ t : ℤ, (∃ z : ℤ, slope*t/(s:ℚ) = (z:ℚ)) → Function.Periodic E t) ∧
      (∀ k : ℤ, (E k).natDegree ≤ d+1 ∧ (E k).coeff (d+1) =
        P.coeff d * ((slope/(s:ℚ))^(d+1)/(d+1:ℕ))) := by
  obtain ⟨E,hE,hper,htop,_⟩ := one_residue_finite_calculus_with_phase slope hslope s r d hr P hP
  exact ⟨E,hE,hper,htop⟩

#print axioms one_residue_finite_calculus_with_phase
#print axioms one_residue_finite_calculus

#print axioms slicePrefixPolynomial_second_difference

#print axioms slicePrefixPolynomial_eval
#print axioms slicePrefixPolynomial_periodic
#print axioms slicePrefixPolynomial_top
end
end KiwiLean.R001
