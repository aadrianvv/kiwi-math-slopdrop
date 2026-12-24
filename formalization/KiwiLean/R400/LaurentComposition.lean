import KiwiLean.R400.LaurentTaylor
import KiwiLean.R400.ShiftedLogComposition

/-!
# R400 §6: exact analytic majorant (11)

The coefficients used here are those of the actual composed periodic
logarithm. The linear derivative term is combined before taking norms.
The finite folded numerical row controls the total absolute mass needed
for both nested Taylor series.
-/

set_option autoImplicit false
open ENNReal

namespace KiwiLean.R400.LaurentCauchy

noncomputable section

private def qRow (p : ℤ → ℂ) (n : ℤ) : ℂ := (n : ℂ) * p n
private def QRow (P : ℤ → ℝ≥0∞) (n : ℤ) : ℝ≥0∞ := (n.natAbs : ℝ≥0∞) * P n
private def linearRow (t : ℕ) (p : ℤ → ℂ) (n : ℤ) : ℂ :=
  ((n - (t : ℤ) : ℤ) : ℂ) * p n
private def linearCap (t : ℕ) (P : ℤ → ℝ≥0∞) (n : ℤ) : ℝ≥0∞ :=
  ((n - (t : ℤ)).natAbs : ℝ≥0∞) * P n

/-- Each scalar is an actual original H harmonic times the constant phase. -/
def shiftedHarmonicWeight (h : ℤ → ℂ) (offset : ℂ) (j : ℕ) (negative : Bool) : ℂ :=
  h (harmonicIndex j negative) * Complex.exp ((harmonicIndex j negative : ℂ) * offset)

private def signedRow (a : ℤ → ℂ) (w : ℕ → Bool → ℂ) (j : ℕ)
    (negative : Bool) (n : ℤ) : ℂ :=
  ∑' k : ℕ, harmonicTerm a (harmonicIndex j negative) (w j negative) k n

private def signedCap (A : ℤ → ℝ≥0∞) (W : ℕ → Bool → ℝ≥0∞) (j : ℕ)
    (negative : Bool) (n : ℤ) : ℝ≥0∞ :=
  ∑' k : ℕ, harmonicCap A (harmonicIndex j negative) (W j negative) k n

private def pairRow (a : ℤ → ℂ) (w : ℕ → Bool → ℂ) (i : ℕ) (n : ℤ) : ℂ :=
  signedRow a w (i + 1) false n + signedRow a w (i + 1) true n

private def pairCap (A : ℤ → ℝ≥0∞) (W : ℕ → Bool → ℝ≥0∞) (i : ℕ) (n : ℤ) : ℝ≥0∞ :=
  signedCap A W (i + 1) false n + signedCap A W (i + 1) true n

private def logRow (q : ℤ → ℂ) (n : ℤ) : ℂ := ∑' k : ℕ, logTailTerm q k n

private def logCap (Q : ℤ → ℝ≥0∞) (n : ℤ) : ℝ≥0∞ := ∑' k : ℕ, logTailCap Q k n

private def outerRow (a : ℤ → ℂ) (w : ℕ → Bool → ℂ) (n : ℤ) : ℂ :=
  ∑' i : ℕ, pairRow a w i n

private def outerCap (A : ℤ → ℝ≥0∞) (W : ℕ → Bool → ℝ≥0∞) (n : ℤ) : ℝ≥0∞ :=
  ∑' i : ℕ, pairCap A W i n

private theorem signedCap_eq (A : ℤ → ℝ≥0∞) (W : ℕ → Bool → ℝ≥0∞)
    (j : ℕ) (negative : Bool) (n : ℤ) :
    signedCap A W j negative n = W j negative * ∑' k : ℕ, (j : ℝ≥0∞) ^ k *
      dividedLaurentPower A id k (n - harmonicIndex j negative) := by
  have freq : (harmonicIndex j negative).natAbs = j := by cases negative <;> simp [harmonicIndex]
  simp only [signedCap, harmonicCap, freq, ENNReal.tsum_mul_left]

private theorem charge11_split (t : ℕ) (A : ℤ → ℝ≥0∞) (W : ℕ → Bool → ℝ≥0∞) (n : ℤ) :
    charge11 t A W n = linearCap t A n + logCap (QRow A) n + outerCap A W n := by
  simp only [charge11, linearCap, logCap, logTailCap, outerCap, pairCap, signedCap_eq]
  rfl

private theorem enorm_signedRow_le {a : ℤ → ℂ} {A : ℤ → ℝ≥0∞}
    (major : ∀ n, ‖a n‖ₑ ≤ A n) {w : ℕ → Bool → ℂ} {W : ℕ → Bool → ℝ≥0∞}
    (weight : ∀ j s, ‖w j s‖ₑ ≤ W j s) (j : ℕ) (s : Bool) (n : ℤ) :
    ‖signedRow a w j s n‖ₑ ≤ signedCap A W j s n := by
  unfold signedRow signedCap
  exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun k =>
    enorm_harmonicTerm_le major _ (weight j s) k n)

private theorem enorm_pairRow_le {a : ℤ → ℂ} {A : ℤ → ℝ≥0∞}
    (major : ∀ n, ‖a n‖ₑ ≤ A n) {w : ℕ → Bool → ℂ} {W : ℕ → Bool → ℝ≥0∞}
    (weight : ∀ j s, ‖w j s‖ₑ ≤ W j s) (i : ℕ) (n : ℤ) :
    ‖pairRow a w i n‖ₑ ≤ pairCap A W i n := by
  unfold pairRow pairCap
  exact (enorm_add_le _ _).trans
    (add_le_add (enorm_signedRow_le major weight _ _ _) (enorm_signedRow_le major weight _ _ _))

private theorem enorm_logRow_le {q : ℤ → ℂ} {Q : ℤ → ℝ≥0∞}
    (major : ∀ n, ‖q n‖ₑ ≤ Q n) (n : ℤ) : ‖logRow q n‖ₑ ≤ logCap Q n := by
  unfold logRow logCap
  exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun k => enorm_logTailTerm_le major k n)

private theorem enorm_outerRow_le {a : ℤ → ℂ} {A : ℤ → ℝ≥0∞}
    (major : ∀ n, ‖a n‖ₑ ≤ A n) {w : ℕ → Bool → ℂ} {W : ℕ → Bool → ℝ≥0∞}
    (weight : ∀ j s, ‖w j s‖ₑ ≤ W j s) (n : ℤ) :
    ‖outerRow a w n‖ₑ ≤ outerCap A W n := by
  unfold outerRow outerCap
  exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i =>
    enorm_pairRow_le major weight i n)

private theorem qMajor {a : ℤ → ℂ} {A : ℤ → ℝ≥0∞}
    (major : ∀ n, ‖a n‖ₑ ≤ A n) (n : ℤ) : ‖qRow a n‖ₑ ≤ QRow A n := by
  simpa [qRow, QRow] using
    (enorm_linearCancellation_le major 0 n)

private theorem charge_components (t : ℕ) (A : ℤ → ℝ≥0∞) (W : ℕ → Bool → ℝ≥0∞) (n : ℤ) :
    linearCap t A n ≤ charge11 t A W n ∧ logCap (QRow A) n ≤ charge11 t A W n ∧
      outerCap A W n ≤ charge11 t A W n := by
  rw [charge11_split]
  exact ⟨le_trans (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_right zero_le),
    le_trans (le_add_of_nonneg_left zero_le) (le_add_of_nonneg_right zero_le),
    le_add_of_nonneg_left zero_le⟩

/-- The exact row of nonconstant charges; its zero coefficient need not
vanish. Only the supplied extra additive constant is ignored at mode n≠0. -/
private def remainderRow (t : ℕ) (p : ℤ → ℂ) (w : ℕ → Bool → ℂ) (n : ℤ) : ℂ :=
  linearRow t p n + logRow (qRow p) n + outerRow p w n

private theorem remainder_dom {p : ℤ → ℂ} {A : ℤ → ℝ≥0∞}
    (major : ∀ n, ‖p n‖ₑ ≤ A n) {w : ℕ → Bool → ℂ} {W : ℕ → Bool → ℝ≥0∞}
    (weights : ∀ j s, ‖w j s‖ₑ ≤ W j s) (t : ℕ) (n : ℤ) :
    ‖remainderRow t p w n‖ₑ ≤ charge11 t A W n := by
  rw [charge11_split]
  exact (enorm_add_le _ _).trans (add_le_add
    ((enorm_add_le _ _).trans (add_le_add (enorm_linearCancellation_le major t n)
      (enorm_logRow_le (qMajor major) n)))
    (enorm_outerRow_le major weights n))

private theorem mass_of_coefficient_dom {f : ℤ → ℂ} {F : ℤ → ℝ≥0∞}
    (finite : (∑' n : ℤ, F n) ≠ ∞) (dom : ∀ n, ‖f n‖ₑ ≤ F n) : mass f ≠ ∞ :=
  ne_top_of_le_ne_top finite (ENNReal.tsum_le_tsum dom)

private theorem sum_pairMass_finite {a : ℤ → ℂ} {A : ℤ → ℝ≥0∞}
    (major : ∀ n, ‖a n‖ₑ ≤ A n) {w : ℕ → Bool → ℂ} {W : ℕ → Bool → ℝ≥0∞}
    (weights : ∀ j s, ‖w j s‖ₑ ≤ W j s) (finite : (∑' n : ℤ, outerCap A W n) ≠ ∞) :
    (∑' i : ℕ, mass (pairRow a w i)) ≠ ∞ := by
  unfold mass
  apply ne_top_of_le_ne_top finite
  rw [ENNReal.tsum_comm (f := fun (i : ℕ) (n : ℤ) => ‖pairRow a w i n‖ₑ)]
  exact ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun i => enorm_pairRow_le major weights i n

private theorem signedCap_le_outer (A : ℤ → ℝ≥0∞) (W : ℕ → Bool → ℝ≥0∞)
    (i : ℕ) (s : Bool) (n : ℤ) : signedCap A W (i + 1) s n ≤ outerCap A W n := by
  have oneSign : signedCap A W (i + 1) s n ≤ pairCap A W i n := by
    cases s
    · exact le_add_of_nonneg_right zero_le
    · exact le_add_of_nonneg_left zero_le
  exact oneSign.trans (ENNReal.le_tsum (f := fun k => pairCap A W k n) i)


variable {T : ℝ}

private theorem value_outerRow {a : ℤ → ℂ} {A : ℤ → ℝ≥0∞}
    (ha : mass a ≠ ∞) (major : ∀ n, ‖a n‖ₑ ≤ A n) {w : ℕ → Bool → ℂ}
    {W : ℕ → Bool → ℝ≥0∞} (weights : ∀ j s, ‖w j s‖ₑ ≤ W j s)
    (finite : (∑' n : ℤ, outerCap A W n) ≠ ∞) (x : AddCircle T) :
    value (outerRow a w) x =
      ∑' i : ℕ, (
        w (i + 1) false * fourier (harmonicIndex (i + 1) false) x *
          Complex.exp ((harmonicIndex (i + 1) false : ℂ) * value a x) +
        w (i + 1) true * fourier (harmonicIndex (i + 1) true) x *
          Complex.exp ((harmonicIndex (i + 1) true : ℂ) * value a x)) := by
  have capFinite (i : ℕ) (s : Bool) : (∑' n : ℤ, signedCap A W (i + 1) s n) ≠ ∞ :=
    ne_top_of_le_ne_top finite (ENNReal.tsum_le_tsum (signedCap_le_outer A W i s))
  have rowFinite (i : ℕ) (s : Bool) : mass (signedRow a w (i + 1) s) ≠ ∞ :=
    mass_of_coefficient_dom (capFinite i s) (enorm_signedRow_le major weights _ _)
  have evalSigned (i : ℕ) (s : Bool) : value (signedRow a w (i + 1) s) x =
      w (i + 1) s * fourier (harmonicIndex (i + 1) s) x *
        Complex.exp ((harmonicIndex (i + 1) s : ℂ) * value a x) :=
    value_expHarmonic ha major _ (weights _ _) x (capFinite i s)
  unfold outerRow
  rw [value_tsum _ (sum_pairMass_finite major weights finite)]
  refine tsum_congr fun i => ?_
  unfold pairRow
  rw [value_add (rowFinite i false) (rowFinite i true), evalSigned, evalSigned]

open StripFourier (period point)

private theorem atAngle (theta : ℝ) (j : ℤ) :
    (@fourier period j) (theta : AddCircle period) =
      Complex.exp ((theta : ℂ) * Complex.I * (j : ℂ)) := by
  rw [fourier_coe_apply]
  unfold period
  push_cast
  congr 1
  have piNonzero : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- From the actual p, p′ and H Laurent expansions, derive the exact
coefficientwise comparison (11) for the actual composed periodic log.
No coefficient comparison is assumed as an input. The supplied finite
charge mass can be checked in finitely many residue bins. -/
theorem composedPeriodicLog_majorized (t : ℕ) (offset : ℂ) (p H : ℂ → ℂ) {a : ℤ → ℂ}
    (h : ℤ → ℂ) (A : ℤ → ℝ≥0∞) (W : ℕ → Bool → ℝ≥0∞)
    (aFinite : mass a ≠ ∞) (qFinite : mass (fun n : ℤ => (n : ℂ) * a n) ≠ ∞)
    (aBound : ∀ n, ‖a n‖ₑ ≤ A n)
    (wBound : ∀ j : ℕ, 0 < j → ∀ s : Bool, ‖shiftedHarmonicWeight h offset j s‖ₑ ≤ W j s)
    (finiteCharge : (∑' n : ℤ, charge11 t A W n) ≠ ∞)
    (pExpansion : ∀ theta : ℝ, value a (theta : AddCircle period) = p (point 0 theta))
    (derivativeExpansion : ∀ theta : ℝ,
      value (fun n : ℤ => (n : ℂ) * a n) (theta : AddCircle period) = deriv p (point 0 theta))
    (smallDerivative : ∀ theta : ℝ, ‖deriv p (point 0 theta)‖ < 1)
    (hExpansion : ∀ theta : ℝ,
      let v := shiftedLift offset p (point 0 theta)
      HasSum (fun i : ℕ =>
        h (harmonicIndex (i + 1) false) * Complex.exp ((harmonicIndex (i + 1) false : ℂ) * v) +
        h (harmonicIndex (i + 1) true) * Complex.exp ((harmonicIndex (i + 1) true : ℂ) * v))
        (H v - h 0))
    (n : ℤ) (nonzero : n ≠ 0) :
    ‖StripFourier.coefficient (composedPeriodicLog offset p H (-(t : ℤ))) n‖ₑ ≤ charge11 t A W n := by
  let w (j : ℕ) (s : Bool) : ℂ := if j = 0 then 0 else shiftedHarmonicWeight h offset j s
  have weights (j : ℕ) (s : Bool) : ‖w j s‖ₑ ≤ W j s := by
    by_cases hj : j = 0
    · simp [w, hj]
    · simpa only [w, hj, ite_false] using wBound j (Nat.pos_of_ne_zero hj) s
  have finiteL : (∑' n : ℤ, linearCap t A n) ≠ ∞ :=
    ne_top_of_le_ne_top finiteCharge (ENNReal.tsum_le_tsum fun k => (charge_components t A W k).1)
  have finiteQ : (∑' n : ℤ, logCap (QRow A) n) ≠ ∞ :=
    ne_top_of_le_ne_top finiteCharge (ENNReal.tsum_le_tsum fun k => (charge_components t A W k).2.1)
  have finiteH : (∑' n : ℤ, outerCap A W n) ≠ ∞ :=
    ne_top_of_le_ne_top finiteCharge (ENNReal.tsum_le_tsum fun k => (charge_components t A W k).2.2)
  have linearFinite : mass (linearRow t a) ≠ ∞ :=
    mass_of_coefficient_dom finiteL (enorm_linearCancellation_le aBound t)
  have logFinite : mass (logRow (qRow a)) ≠ ∞ :=
    mass_of_coefficient_dom finiteQ (enorm_logRow_le (qMajor aBound))
  have outerFinite : mass (outerRow a w) ≠ ∞ :=
    mass_of_coefficient_dom finiteH (enorm_outerRow_le aBound weights)
  have firstFinite : mass (fun k => linearRow t a k + logRow (qRow a) k) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨linearFinite, logFinite⟩) (mass_add_le _ _)
  have remFinite : mass (remainderRow t a w) ≠ ∞ :=
    mass_of_coefficient_dom finiteCharge (remainder_dom aBound weights t)
  let const : ℂ := -(t : ℂ) * offset + h 0
  let full (k : ℤ) : ℂ := monomial 0 const k + remainderRow t a w k
  have fullFinite : mass full ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨?_, remFinite⟩) (mass_add_le _ _)
    simpa only [mass_monomial] using (enorm_ne_top (x := const))
  have val (theta : ℝ) :
      value full (theta : AddCircle period) = composedPeriodicLog offset p H (-(t : ℤ)) (point 0 theta) := by
    let x : AddCircle period := theta
    have pRep : value a x = p (point 0 theta) := pExpansion theta
    have qRep : value (qRow a) x = deriv p (point 0 theta) := derivativeExpansion theta
    have qSmall : ‖value (qRow a) x‖ < 1 := by rw [qRep]; exact smallDerivative theta
    have fourierExp (j : ℤ) :
        fourier j x = Complex.exp ((j : ℂ) * point 0 theta) := by
      change @fourier period j (theta : AddCircle period) = _
      rw [atAngle]
      congr 1
      simp only [point, Complex.ofReal_zero, zero_add]
      ring
    have factor (j : ℕ) (pos : 0 < j) (s : Bool) :
        w j s * fourier (harmonicIndex j s) x *
          Complex.exp ((harmonicIndex j s : ℂ) * value a x) =
        h (harmonicIndex j s) * Complex.exp ((harmonicIndex j s : ℂ) *
          shiftedLift offset p (point 0 theta)) := by
      rw [fourierExp, pRep]
      simp only [w, pos.ne', ite_false, shiftedHarmonicWeight, shiftedLift, mul_add, Complex.exp_add]
      ring
    have Hactual : value (outerRow a w) x = H (shiftedLift offset p (point 0 theta)) - h 0 := by
      rw [value_outerRow aFinite aBound weights finiteH]
      simp_rw [factor _ (Nat.succ_pos _)]
      exact (hExpansion theta).tsum_eq
    change value full x = _
    change value (fun k => monomial 0 const k + remainderRow t a w k) x = _
    rw [value_add (by simp) remFinite, value_monomial]
    rw [fourier_zero, mul_one]
    unfold remainderRow
    rw [value_add firstFinite outerFinite, value_add linearFinite logFinite, Hactual]
    have linearVal : value (linearRow t a) x =
        -(t : ℂ) * value a x + value (qRow a) x := value_linearCancellation t aFinite qFinite x
    have logVal : value (logRow (qRow a)) x =
        Complex.log (1 + value (qRow a) x) - value (qRow a) x :=
      value_logTail (q := qRow a) qFinite (qMajor aBound) x qSmall finiteQ
    rw [linearVal, logVal, pRep, qRep]
    simp only [composedPeriodicLog, Int.cast_neg, Int.cast_natCast]
    dsimp only [const]
    ring
  have fullExp (theta : ℝ) :
      HasSum (fun k : ℤ => full k * Complex.exp ((theta : ℂ) * Complex.I * (k : ℂ)))
        (composedPeriodicLog offset p H (-(t : ℤ)) (point 0 theta)) := by
    have has : HasSum (fun k : ℤ => full k * @fourier period k (theta : AddCircle period))
        (value full (theta : AddCircle period)) :=
      (normValue_summable fullFinite (theta : AddCircle period)).of_norm.hasSum
    simpa only [atAngle, val theta] using has
  rw [stripCoefficient_of_hasLaurent fullFinite fullExp]
  change ‖monomial 0 const n + remainderRow t a w n‖ₑ ≤ _
  rw [show monomial 0 const n = 0 by simp [monomial, nonzero], zero_add]
  exact remainder_dom aBound weights t n

/-- A checked row supplies the one aggregate finite-mass requirement of the
analytic composition theorem. Use `replayMajorantCellRow_dom` for its bin cap. -/
theorem charge11_finite_of_checked_row (t : ℕ) (A : ℤ → ℝ≥0∞) (W : ℕ → Bool → ℝ≥0∞)
    (D : PackedMajorantRow)
    (bins : ∀ r, foldLaurent 20 (charge11 t A W) r ≤ decodeEntry (packedSlot D r)) :
    (∑' n : ℤ, charge11 t A W n) ≠ ∞ :=
  finite_mass_of_finite_fold fun r =>
    ne_top_of_le_ne_top (by simp [decodeEntry]) (bins r)

/-- The constant phase uses the correct signed cell endpoint: upper for
positive frequencies, and lower for negative frequencies. -/
theorem shiftedWeight_le_cell {offset : ℂ} (lower upper : ℤ) (h : ℤ → ℂ)
    (H : ℕ → Bool → ℝ≥0∞) (lo : (lower : ℝ) / 1000 ≤ offset.re)
    (hi : offset.re ≤ (upper : ℝ) / 1000)
    (hCap : ∀ j : ℕ, 0 < j → ∀ s : Bool, ‖h (harmonicIndex j s)‖ₑ ≤ H j s)
    (j : ℕ) (positive : 0 < j) (s : Bool) :
    ‖shiftedHarmonicWeight h offset j s‖ₑ ≤ cellHarmonicWeight lower upper H j s := by
  have realPart :
      ((harmonicIndex j s : ℂ) * offset).re = (harmonicIndex j s : ℝ) * offset.re := by
    simp [Complex.mul_re]
  have realCap : (harmonicIndex j s : ℝ) * offset.re ≤ (expArgument lower upper j s : ℝ) := by
    cases s
    · have bound := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) j)
      simp [harmonicIndex, expArgument]
      nlinarith only [bound]
    · have bound := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) j)
      simp [harmonicIndex, expArgument]
      nlinarith only [bound]
  have expNorm : ‖Complex.exp ((harmonicIndex j s : ℂ) * offset)‖ₑ =
      ENNReal.ofReal (Real.exp ((harmonicIndex j s : ℝ) * offset.re)) := by
    rw [← ofReal_norm, Complex.norm_exp, realPart]
  rw [shiftedHarmonicWeight, enorm_mul, expNorm, cellHarmonicWeight]
  exact mul_le_mul' (hCap j positive s) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr realCap))

/-- The existing certified numerical readout applies to the actual
analytic coefficients of the composed log. The analytic input consists
of the honest Laurent expansions, the coefficient bounds and the
derivative radius condition, not an assumed instance of (11). -/
theorem replayMajorantCell_sound_of_laurent
    (t k : ℕ) (result : ℚ × ℚ) (accepted : replayMajorantCell t k = .ok result)
    (offset : ℂ) (p H : ℂ → ℂ) {a : ℤ → ℂ} (h : ℤ → ℂ)
    (A : ℤ → ℝ≥0∞) (Hcap : ℕ → Bool → ℝ≥0∞)
    (zero : A 0 = 0)
    (near : ∀ i < 16, ∀ s, A (harmonicIndex (i + 1) s) ≤
      boundRat (initialCoefficientCap (shiftLower k) (shiftUpper k) (i + 1) s))
    (far : ∀ i : ℕ, ∀ s, A (harmonicIndex (i + 17) s) ≤
      ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ (i + 17)))
    (nearTable : ∀ i < 10, ∀ s,
      Hcap (i + 1) s ≤ (coefficientMillionths t s (i + 1) : ℝ≥0∞) / (10 ^ 6 : ℝ≥0∞))
    (farTable : ∀ n ≥ 11, ∀ s, Hcap n s ≤
      ENNReal.ofReal ((3000 / (n : ℝ)) * (1 / 6 : ℝ) ^ n))
    (lo : (shiftLower k : ℝ) / 1000 ≤ offset.re)
    (hi : offset.re ≤ (shiftUpper k : ℝ) / 1000)
    (aFinite : mass a ≠ ∞) (qFinite : mass (fun n : ℤ => (n : ℂ) * a n) ≠ ∞)
    (aBound : ∀ n, ‖a n‖ₑ ≤ A n)
    (weight : ∀ j : ℕ, 0 < j → ∀ s : Bool, ‖h (harmonicIndex j s)‖ₑ ≤ Hcap j s)
    (pExpansion : ∀ theta : ℝ, value a (theta : AddCircle period) = p (point 0 theta))
    (derivativeExpansion : ∀ theta : ℝ,
      value (fun n : ℤ => (n : ℂ) * a n) (theta : AddCircle period) = deriv p (point 0 theta))
    (smallDerivative : ∀ theta : ℝ, ‖deriv p (point 0 theta)‖ < 1)
    (hExpansion : ∀ theta : ℝ,
      let v := shiftedLift offset p (point 0 theta)
      HasSum (fun i : ℕ =>
        h (harmonicIndex (i + 1) false) * Complex.exp ((harmonicIndex (i + 1) false : ℂ) * v) +
        h (harmonicIndex (i + 1) true) * Complex.exp ((harmonicIndex (i + 1) true : ℂ) * v))
        (H v - h 0))
    {rho : ℝ≥0∞} (radius : rho ≤ boundRat majorantRatio) :
    let gamma (n : ℕ) := ‖StripFourier.coefficient (composedPeriodicLog offset p H (-(t : ℤ))) n‖ₑ
    rho * gamma 1 ≤ boundRat result.1 ∧
      (∑' i : ℕ, rho ^ (i + 2) * gamma (i + 2)) ≤ boundRat result.2 := by
  intro gamma
  have finite : (∑' n : ℤ, charge11 t A (cellHarmonicWeight (shiftLower k) (shiftUpper k) Hcap) n) ≠ ∞ := by
    cases row : replayMajorantCellRow t k with
    | error msg => simp [replayMajorantCell, row] at accepted
    | ok D =>
      exact charge11_finite_of_checked_row t A _ D
        (replayMajorantCellRow_dom t k D row A zero near far Hcap nearTable farTable)
  apply replayMajorantCell_sound t k result accepted A zero near far Hcap nearTable farTable gamma radius
  intro n positive
  have nz : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr positive.ne'
  exact composedPeriodicLog_majorized t offset p H h A _ aFinite qFinite aBound
    (shiftedWeight_le_cell _ _ h Hcap lo hi weight) finite pExpansion derivativeExpansion smallDerivative
    hExpansion n nz


end
end KiwiLean.R400.LaurentCauchy
