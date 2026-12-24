module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R402 §4: the leading coefficient of one moving-root term

Use formal outer parameter λ and ordinary t-derivatives. After the
homogeneous Q test contributes λ^q, differentiating the root factor at most
m times leaves order at least r. Only the m-th derivative on the root
factor alone contributes at λ^(q+r).
-/

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KiwiLean.R402.MixedJetLeadingTerm

abbrev Series (K : Type*) [CommRing K] := PowerSeries K
abbrev Test (K : Type*) [CommRing K] := Polynomial (Series K)

noncomputable section

variable {K : Type*} [CommRing K]

/-- Ordinary derivative in t, evaluated at the moving root, not a Hasse derivative. -/
def derivativeAt (h : ℕ) (G : Test K) (z : Series K) : Series K :=
  (Polynomial.derivative^[h] G).eval z

private theorem coeff_weighted_pow_at_or_before (a w : Series K) {d i : ℕ} (le : i ≤ d) :
    PowerSeries.coeff i (a * (PowerSeries.X * w) ^ d) =
      if i = d then a.constantCoeff * w.constantCoeff ^ d else 0 := by
  rw [mul_pow, show a * (PowerSeries.X ^ d * w ^ d) =
    PowerSeries.X ^ d * (a * w ^ d) by ac_rfl, PowerSeries.coeff_X_pow_mul']
  by_cases equal : i = d
  · subst i
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [ite_eq_right equal, ite_eq_right (by omega)]

/-- For multiplicity m+1, a t-derivative of order h ≤ m can contribute at λ^r only
when h=m. All m derivatives must hit the root power (t-t₀)^(r+m). -/
theorem weighted_root_derivative_coeff (a z : Series K) (t₀ : K)
    (center : z.constantCoeff = t₀) (G : Test K) {r m h i : ℕ} (h_le : h ≤ m) (i_le : i ≤ r) :
    PowerSeries.coeff i
      (a * derivativeAt h (G * (Polynomial.X - Polynomial.C (PowerSeries.C t₀)) ^ (r + m)) z) =
      if i = r ∧ h = m then
        a.constantCoeff * ((r + m).descFactorial m : K) * (G.eval z).constantCoeff *
          (PowerSeries.coeff 1 z) ^ r
      else 0 := by
  obtain ⟨w, hw⟩ : (PowerSeries.X : Series K) ∣ z - PowerSeries.C t₀ := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, center, sub_self]
  have motion : w.constantCoeff = PowerSeries.coeff 1 z := by
    have at_first := PowerSeries.coeff_X_pow_mul' w 1 1
    simp only [pow_one, le_refl, ite_true, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at at_first
    have c := congrArg (PowerSeries.coeff 1) hw
    simpa [at_first, PowerSeries.coeff_C] using c.symm
  rw [derivativeAt, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum, mul_sum, map_sum]
  have term (j : ℕ) (hj : j ∈ range (h + 1)) :
      PowerSeries.coeff i (a * Polynomial.eval z
        (h.choose j • (Polynomial.derivative^[h - j] G *
          Polynomial.derivative^[j] ((Polynomial.X - Polynomial.C (PowerSeries.C t₀)) ^ (r + m))))) =
        if i = r + m - j then
          (a * (h.choose j : Series K) * ((r + m).descFactorial j : Series K) *
            (Polynomial.derivative^[h - j] G).eval z).constantCoeff *
            (PowerSeries.coeff 1 z) ^ (r + m - j)
        else 0 := by
    rw [mem_range] at hj
    simp only [Polynomial.iterate_derivative_X_sub_pow, nsmul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hw, Polynomial.eval_natCast]
    rw [show a * ((h.choose j : Series K) * ((Polynomial.derivative^[h - j] G).eval z *
        (((r + m).descFactorial j : Series K) * (PowerSeries.X * w) ^ (r + m - j)))) =
      (a * (h.choose j : Series K) * ((r + m).descFactorial j : Series K) *
        (Polynomial.derivative^[h - j] G).eval z) * (PowerSeries.X * w) ^ (r + m - j) by ac_rfl,
      coeff_weighted_pow_at_or_before _ _ (by omega), motion]
  by_cases top : i = r ∧ h = m
  · obtain ⟨ir, hm⟩ := top
    subst i
    subst h
    rw [ite_eq_left ⟨rfl, rfl⟩, sum_eq_single m]
    · rw [term m (mem_range.mpr (Nat.lt_succ_self _))]
      simp
    · intro j hj different
      rw [term j hj]
      rw [mem_range] at hj
      exact ite_eq_right (by omega)
    · simp
  · rw [ite_eq_right top]
    apply sum_eq_zero
    intro j hj
    rw [term j hj]
    rw [mem_range] at hj
    exact ite_eq_right (by omega)

/-- A single root's contribution to the Eq.(7) functional on the Eq.(8) test.
Here q is the degree n-r of the homogeneous Q and m+1 the root multiplicity. -/
def oneRootJet (q r m : ℕ) (t₀ : K) (z : Series K)
    (c : Fin (m + 1) → Series K) (G : Test K) : Series K :=
  PowerSeries.X ^ q * ∑ h, c h *
    derivativeAt h.val (G * (Polynomial.X - Polynomial.C (PowerSeries.C t₀)) ^ (r + m)) z

/-- Exact formal Eq.(8)→(9) for one dominant root: vanish below n=q+r; at n only
c_m(0), the undifferentiated other factors, and the linear root motion survive. -/
theorem oneRootJet_leading (q r m : ℕ) (t₀ : K) (z : Series K)
    (center : z.constantCoeff = t₀) (c : Fin (m + 1) → Series K) (G : Test K) :
    (∀ i < q + r, PowerSeries.coeff i (oneRootJet q r m t₀ z c G) = 0) ∧
      PowerSeries.coeff (q + r) (oneRootJet q r m t₀ z c G) =
        (c (Fin.last m)).constantCoeff * ((r + m).descFactorial m : K) *
        (G.eval z).constantCoeff * (PowerSeries.coeff 1 z) ^ r := by
  constructor
  · intro i lt
    rw [oneRootJet, PowerSeries.coeff_X_pow_mul']
    by_cases enough : q ≤ i
    · rw [ite_eq_left enough, map_sum]
      apply sum_eq_zero
      intro h _
      rw [weighted_root_derivative_coeff _ _ t₀ center G (by omega : h.val ≤ m) (by omega)]
      exact ite_eq_right (by omega)
    · exact ite_eq_right enough
  · rw [oneRootJet, PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, map_sum, sum_eq_single (Fin.last m)]
    · rw [weighted_root_derivative_coeff _ _ t₀ center G (by simp) le_rfl]
      simp
    · intro h _ different
      rw [weighted_root_derivative_coeff _ _ t₀ center G (by omega : h.val ≤ m) le_rfl]
      exact ite_eq_right fun hx => different (Fin.ext hx.2)
    · simp

/-- At degree zero in λ, the polynomial in t is evaluated at the frozen support root. -/
theorem constantCoeff_eval_movingRoot (t₀ : K) (z : Series K) (center : z.constantCoeff = t₀)
    (G : Test K) :
    (G.eval z).constantCoeff = (G.map PowerSeries.constantCoeff).eval t₀ := by
  rw [← center, Polynomial.eval_map_apply]

/-- For an actual moving surface-root factor of multiplicity m, all ordinary derivatives
of orders h<m vanish after evaluation at that same moving root. -/
theorem surface_derivativeAt_eq_zero (z : Series K) (G : Test K) {h m : ℕ} (lower : h < m) :
    derivativeAt h (G * (Polynomial.X - Polynomial.C z) ^ m) z = 0 := by
  obtain ⟨R, hR⟩ := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd h
    (show (Polynomial.X - Polynomial.C z) ^ m ∣ G * (Polynomial.X - Polynomial.C z) ^ m from
      ⟨G, mul_comm _ _⟩)
  rw [derivativeAt, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]

/-- Normalization of the surviving ordinary-derivative factor in characteristic zero. -/
theorem root_derivative_factorial {F : Type*} [Field F] [CharZero F] (r m : ℕ) :
    ((r + m).descFactorial m : F) = ((r + m).factorial : F) / (r.factorial : F) := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))).mpr
  rw [← Nat.cast_mul, mul_comm]
  exact_mod_cast (by
    have h := Nat.factorial_mul_descFactorial (show m ≤ r + m by omega)
    rwa [Nat.add_sub_cancel] at h :
    r.factorial * (r + m).descFactorial m = (r + m).factorial)


/-- The factors belonging to the other dominant roots, with m_i denoting their
highest derivative index (so their multiplicity is m_i+1). -/
def otherRootFactors {s : ℕ} (t : Fin s → K) (m : Fin s → ℕ) (r : ℕ) (j : Fin s) : Test K :=
  ∏ i ∈ univ.erase j, (Polynomial.X - Polynomial.C (PowerSeries.C (t i))) ^ (r + m i)

/-- The scalar τ_j in Eq.(9). The H and Q evaluations are not included in it. -/
def rootAmplitude {s : ℕ} (t : Fin s → K) (m : Fin s → ℕ) (r : ℕ) (j : Fin s)
    (topWeight surfaceValue : K) : K :=
  topWeight * ((r + m j).descFactorial (m j) : K) * surfaceValue *
    ∏ i ∈ univ.erase j, (t j - t i) ^ (r + m i)

private theorem constantCoeff_otherRootFactors {s : ℕ} (t : Fin s → K) (m : Fin s → ℕ)
    (r : ℕ) (j : Fin s) (z : Series K) (center : z.constantCoeff = t j) :
    ((otherRootFactors t m r j).eval z).constantCoeff =
      ∏ i ∈ univ.erase j, (t j - t i) ^ (r + m i) := by
  simp only [otherRootFactors, Polynomial.eval_prod, map_prod, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_pow, map_sub,
    PowerSeries.constantCoeff_C, center]

/-- The surviving coefficient in the explicit Eq.(8) product, with the H and Q
evaluations displayed separately as in Eq.(9). Q here is the remaining t-polynomial
after removing its forced outer λ^q factor. -/
theorem oneRootJet_eq9 {s : ℕ} (t : Fin s → K) (m : Fin s → ℕ) (q r : ℕ) (j : Fin s)
    (z : Series K) (center : z.constantCoeff = t j) (c : Fin (m j + 1) → Series K)
    (H Q P : Test K) :
    PowerSeries.coeff (q + r)
      (oneRootJet q r (m j) (t j) z c (H * Q * P * otherRootFactors t m r j)) =
      rootAmplitude t m r j (c (Fin.last (m j))).constantCoeff (P.eval z).constantCoeff *
        (H.eval z).constantCoeff * (Q.eval z).constantCoeff * (PowerSeries.coeff 1 z) ^ r := by
  rw [(oneRootJet_leading q r (m j) (t j) z center c _).2]
  simp only [Polynomial.eval_mul, map_mul, constantCoeff_otherRootFactors t m r j z center,
    rootAmplitude]
  ac_rfl

/-- The geometry-provided nonzero top Hermite coefficient, avoidance of P=0 and
distinctness of the support roots imply that τ_j itself is nonzero. -/
theorem rootAmplitude_ne_zero {F : Type*} [Field F] [CharZero F] {s : ℕ}
    {t : Fin s → F} (distinct : Function.Injective t) (m : Fin s → ℕ) (r : ℕ) (j : Fin s)
    {topWeight surfaceValue : F} (top : topWeight ≠ 0) (offSurface : surfaceValue ≠ 0) :
    rootAmplitude t m r j topWeight surfaceValue ≠ 0 := by
  have factorial : ((r + m j).descFactorial (m j) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
  unfold rootAmplitude
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero top factorial) offSurface)
  apply prod_ne_zero_iff.mpr
  intro i hi
  exact pow_ne_zero _ (sub_ne_zero.mpr fun same => (mem_erase.mp hi).1 (distinct same).symm)

end

end KiwiLean.R402.MixedJetLeadingTerm
