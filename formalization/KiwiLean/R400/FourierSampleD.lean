module

public import KiwiLean.R400.FourierIntervalReplay
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# R400 §5: certified values of the original sample formula

The finite program follows `checks/general.py`:140–164 at Kiwi main
fbd11aa70792ef21f83c97d8dd8155b7314b6ed3. This file consumes the earlier
certified rectangular interval replay, then proves the actual weighted and
unweighted theta sums, including both degree-42 tails in the same rectangle.
-/

namespace KiwiLean.R400.SampleD

open IntervalReplay Finset

/-- The finite table used verbatim by the checker. -/
def thetaCoefficientTable (t n : ℕ) : ℕ :=
  if t = 1 then
    if n = 0 then 1 else if [1, 4, 9, 16, 25, 36].contains n then 2 else 0
  else if [0, 2, 6, 12, 20, 30, 42].contains n then 1 else 0

/-- Test candidate indices through n. Both m^2 and m(m+1) are at least m,
so this finite search detects the exact two supports, not just their first
43 coefficients. -/
def hasThetaIndex (n : ℕ) (f : ℕ → ℕ) : Bool :=
  (List.range (n + 1)).any (fun m => f m == n)

/-- The full coefficients: squares with multiplicity two away from zero
for theta3, and pronic numbers with multiplicity one for theta2. -/
def thetaCoefficient (t n : ℕ) : ℕ :=
  if t = 1 then
    if n = 0 then 1 else if hasThetaIndex n (fun m => m * m) then 2 else 0
  else if hasThetaIndex n (fun m => m * (m + 1)) then 1 else 0

private theorem hasThetaIndex_iff (n : ℕ) (f : ℕ → ℕ)
    (bound : ∀ m, m ≤ f m) :
    hasThetaIndex n f = true ↔ ∃ m, f m = n := by
  unfold hasThetaIndex
  rw [List.any_eq_true]
  constructor
  · rintro ⟨m, _, found⟩
    exact ⟨m, beq_iff_eq.mp found⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le (bound m)), by simp⟩

/-- Exact square support away from the constant coefficient. -/
theorem thetaCoefficient_first (n : ℕ) (positive : n ≠ 0) :
    thetaCoefficient 1 n = 2 ↔ ∃ m : ℕ, m * m = n := by
  have mSq (m : ℕ) : m ≤ m * m := by
    by_cases h : m = 0
    · simp [h]
    · simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (Nat.one_le_iff_ne_zero.mpr h)
  rw [← hasThetaIndex_iff n (fun m => m * m) mSq]
  simp only [thetaCoefficient, ite_eq_right positive]
  split <;> simp_all

/-- Exact support of theta2's series after its q^(1/4) factor. -/
theorem thetaCoefficient_second (t n : ℕ) (second : t ≠ 1) :
    thetaCoefficient t n = 1 ↔ ∃ m : ℕ, m * (m + 1) = n := by
  have lower (m : ℕ) : m ≤ m * (m + 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (by omega : 1 ≤ m + 1)
  rw [← hasThetaIndex_iff n (fun m => m * (m + 1)) lower]
  simp only [thetaCoefficient, ite_eq_right second]
  split <;> simp_all

theorem thetaCoefficient_le_two (t n : ℕ) : thetaCoefficient t n ≤ 2 := by
  unfold thetaCoefficient
  split_ifs <;> omega

theorem thetaCoefficient_small (t n : ℕ) (within : n < 43) :
    thetaCoefficient t n = thetaCoefficientTable t n := by
  by_cases first : t = 1
  · simp only [thetaCoefficient, thetaCoefficientTable, ite_eq_left first]
    interval_cases n <;> decide
  · simp only [thetaCoefficient, thetaCoefficientTable, ite_eq_right first]
    interval_cases n <;> decide

structure ThetaPartialBox where
  numerator : Rectangle
  denominator : Rectangle
  power : Rectangle
  deriving Repr

/-- Sum through n-1, retaining the exact recursive interval for q^n. -/
def thetaPartialBox (t : ℕ) (q : Rectangle) : ℕ → ThetaPartialBox
  | 0 => ⟨Rectangle.real 0, Rectangle.real 0, Rectangle.real 1⟩
  | n + 1 =>
    let stage := thetaPartialBox t q n
    let c := thetaCoefficientTable t n
    ⟨stage.numerator.add ((Rectangle.real (n * c : ℕ)).mul stage.power),
      stage.denominator.add ((Rectangle.real (c : ℤ)).mul stage.power),
      stage.power.mul q⟩

/-- Both coordinates of each truncated theta sum are padded by one common
error allowance. The scale is divisible by 10^23. -/
def thetaPad : Rectangle :=
  let e : RealBox := ⟨(-scale) / (10 ^ 23), scale / (10 ^ 23)⟩
  ⟨e, e⟩

def thetaRatioStage (t : ℕ) (sums : ThetaPartialBox) : Except String Rectangle :=
  match (sums.numerator.add thetaPad).divide (sums.denominator.add thetaPad) with
  | .error msg => .error msg
  | .ok d => .ok (d.add (if t = 1 then Rectangle.real 0 else Rectangle.real 1 4))

def thetaRatioBox (t : ℕ) (q : Rectangle) : Except String Rectangle :=
  thetaRatioStage t (thetaPartialBox t q 43)

noncomputable section

def nomeRadius : ℝ := 23 / 100

private theorem scale_pos_real : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]

private theorem realNat_sound (n : ℕ) : (Rectangle.real (n : ℤ)).Contains (n : ℂ) := by
  simpa only [Int.cast_natCast, Int.cast_one, div_one] using Rectangle.real_sound (n : ℤ) 1 (by decide)

private theorem realInt_sound (n : ℤ) : (Rectangle.real n).Contains (n : ℂ) := by
  simpa only [Int.cast_one, div_one] using Rectangle.real_sound n 1 (by decide)

private theorem realEmbed_sound {a : RealBox} {x : ℝ} (mem : a.Contains x) :
    (embedReal a).Contains (x : ℂ) := by
  have z := RealBox.rational_sound 0 1 (by decide)
  simp only [embedReal, Rectangle.Contains, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mem, by simpa only [Int.cast_zero, zero_div] using z⟩

def modeTerm (c : ℕ → ℕ) (q : ℂ) (n : ℕ) : ℂ := (c n : ℂ) * q ^ n

def powerSeries (c : ℕ → ℕ) (q : ℂ) : ℂ := ∑' n : ℕ, modeTerm c q n

def weightedCoefficient (t n : ℕ) : ℕ := n * thetaCoefficient t n

private theorem geometricMoments :
    HasSum (fun n : ℕ => (n : ℝ) * nomeRadius ^ n)
      (nomeRadius / (1 - nomeRadius) ^ 2) ∧
    HasSum (fun n : ℕ => nomeRadius ^ n) (1 - nomeRadius)⁻¹ := by
  have r0 : (0 : ℝ) ≤ nomeRadius := by norm_num [nomeRadius]
  have r1 : nomeRadius < 1 := by norm_num [nomeRadius]
  have normLt : ‖nomeRadius‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg r0] using r1
  exact ⟨hasSum_coe_mul_geometric_of_norm_lt_one normLt, hasSum_geometric_of_lt_one r0 r1⟩

private theorem growthSummable :
    Summable (fun n : ℕ => 2 * ((n : ℝ) + 1) * nomeRadius ^ n) := by
  have h := (geometricMoments.1.add geometricMoments.2).summable.mul_left (2 : ℝ)
  convert h using 1
  funext n
  ring

private theorem thetaTailEstimate :
    HasSum (fun i : ℕ => 2 * ((i + 43 : ℕ) : ℝ) * nomeRadius ^ (i + 43))
      (2 * nomeRadius ^ 43 * (43 - 42 * nomeRadius) / (1 - nomeRadius) ^ 2) := by
  have moments := (geometricMoments.1.add (geometricMoments.2.mul_left (43 : ℝ))).mul_left
    (2 * nomeRadius ^ 43)
  convert moments using 1
  · funext n
    simp only [Nat.cast_add, pow_add]
    push_cast
    ring
  · have denom : 1 - nomeRadius ≠ 0 := by norm_num [nomeRadius]
    field_simp
    ring

theorem geometricThetaTail_lt :
    2 * nomeRadius ^ 43 * (43 - 42 * nomeRadius) / (1 - nomeRadius) ^ 2 < 1 / (10 : ℝ) ^ 23 := by
  norm_num [nomeRadius]

private theorem termNorm_le {c : ℕ → ℕ} {q : ℂ} (hq : ‖q‖ ≤ nomeRadius) (n k : ℕ)
    (bound : c n ≤ k) : ‖modeTerm c q n‖ ≤ (k : ℝ) * nomeRadius ^ n := by
  have hc : (c n : ℝ) ≤ (k : ℝ) := by exact_mod_cast bound
  rw [modeTerm, norm_mul, Complex.norm_natCast, norm_pow]
  exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg q) hq n)
    (pow_nonneg (norm_nonneg q) n) (Nat.cast_nonneg k)

private theorem modeTermSummable {c : ℕ → ℕ} {q : ℂ} (hq : ‖q‖ ≤ nomeRadius)
    (growth : ∀ n, c n ≤ 2 * (n + 1)) : Summable (modeTerm c q) :=
  Summable.of_norm_bounded growthSummable (fun n => by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
      termNorm_le hq n (2 * (n + 1)) (growth n))

/-- The original cutoff is n<=42, so the missing tail starts at 43. This
same bound applies to the weighted numerator and the unweighted denominator. -/
theorem degree42Error {c : ℕ → ℕ} {q : ℂ} (hq : ‖q‖ ≤ nomeRadius)
    (growth : ∀ n, c n ≤ 2 * (n + 1)) (tailGrowth : ∀ n ≥ 43, c n ≤ 2 * n) :
    ‖powerSeries c q - (∑ n ∈ Finset.range 43, modeTerm c q n)‖ ≤ 1 / (10 : ℝ) ^ 23 := by
  have all := modeTermSummable hq growth
  have splitSeries : powerSeries c q = (∑ n ∈ Finset.range 43, modeTerm c q n) +
      (∑' i : ℕ, modeTerm c q (i + 43)) := (all.sum_add_tsum_nat_add 43).symm
  have tailNorm : Summable (fun i : ℕ => ‖modeTerm c q (i + 43)‖) := by
    exact (all.comp_injective (i := fun n : ℕ => n + 43) (fun _ _ h => Nat.add_right_cancel h)).norm
  have each (i : ℕ) : ‖modeTerm c q (i + 43)‖ ≤
      2 * ((i + 43 : ℕ) : ℝ) * nomeRadius ^ (i + 43) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      termNorm_le hq (i + 43) (2 * (i + 43)) (tailGrowth _ (by omega))
  rw [splitSeries, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm tailNorm).trans
    ((tailNorm.tsum_le_tsum each thetaTailEstimate.summable).trans
      (thetaTailEstimate.tsum_eq.le.trans geometricThetaTail_lt.le))

private theorem padReal_sound {x : ℝ} (small : |x| ≤ 1 / (10 : ℝ) ^ 23) :
    thetaPad.re.Contains x := by
  have large := (mul_le_mul_of_nonneg_left small scale_pos_real.le)
  have eq :
      (scale : ℝ) * (1 / (10 : ℝ) ^ 23) = ((scale / (10 : ℤ) ^ 23 : ℤ) : ℝ) := by norm_num [scale]
  have lowEq : (((-scale) / (10 : ℤ) ^ 23 : ℤ) : ℝ) =
      -((scale / (10 : ℤ) ^ 23 : ℤ) : ℝ) := by norm_num [scale]
  have absBound : |(scale : ℝ) * x| ≤ ((scale / (10 : ℤ) ^ 23 : ℤ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg scale_pos_real.le]
    exact large.trans_eq eq
  simp only [thetaPad, RealBox.Contains, lowEq]
  exact abs_le.mp absBound

private theorem thetaPad_sound {z : ℂ} (small : ‖z‖ ≤ 1 / (10 : ℝ) ^ 23) :
    thetaPad.Contains z :=
  ⟨padReal_sound ((Complex.abs_re_le_norm z).trans small),
    padReal_sound ((Complex.abs_im_le_norm z).trans small)⟩

theorem thetaPartialBox_sound (t n : ℕ) (within : n ≤ 43) {qbox : Rectangle} {q : ℂ}
    (contains : qbox.Contains q) :
    let stage := thetaPartialBox t qbox n
    stage.numerator.Contains (∑ i ∈ Finset.range n, modeTerm (weightedCoefficient t) q i) ∧
    stage.denominator.Contains (∑ i ∈ Finset.range n, modeTerm (thetaCoefficient t) q i) ∧
    stage.power.Contains (q ^ n) := by
  induction n with
  | zero =>
    simp only [thetaPartialBox, Finset.range_zero, Finset.sum_empty, pow_zero]
    exact ⟨by simpa only [Int.cast_zero] using realInt_sound 0,
      by simpa only [Int.cast_zero] using realInt_sound 0,
      by simpa only [Int.cast_one] using realInt_sound 1⟩
  | succ n ih =>
    obtain ⟨numerator, denominator, power⟩ := ih (by omega)
    have c := thetaCoefficient_small t n (by omega)
    simp only [thetaPartialBox, Finset.sum_range_succ, pow_succ, modeTerm]
    refine ⟨Rectangle.add_sound numerator ?_, Rectangle.add_sound denominator ?_,
      Rectangle.mul_sound power contains⟩
    · rw [weightedCoefficient, c]
      exact Rectangle.mul_sound (realNat_sound (n * thetaCoefficientTable t n)) power
    · rw [c]
      exact Rectangle.mul_sound (realNat_sound (thetaCoefficientTable t n)) power

private theorem unweightedError (t : ℕ) {q : ℂ} (hq : ‖q‖ ≤ nomeRadius) :
    ‖powerSeries (thetaCoefficient t) q -
      (∑ n ∈ Finset.range 43, modeTerm (thetaCoefficient t) q n)‖ ≤ 1 / (10 : ℝ) ^ 23 := by
  exact degree42Error hq (fun n => by have := thetaCoefficient_le_two t n; omega)
    (fun n hn => by have := thetaCoefficient_le_two t n; omega)

private theorem weightedError (t : ℕ) {q : ℂ} (hq : ‖q‖ ≤ nomeRadius) :
    ‖powerSeries (weightedCoefficient t) q -
      (∑ n ∈ Finset.range 43, modeTerm (weightedCoefficient t) q n)‖ ≤ 1 / (10 : ℝ) ^ 23 := by
  have all (n : ℕ) : weightedCoefficient t n ≤ 2 * n := by
    unfold weightedCoefficient
    rw [Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_left n (thetaCoefficient_le_two t n)
  exact degree42Error hq (fun n => (all n).trans (by omega)) (fun n _ => all n)

def thetaRatio (t : ℕ) (q : ℂ) : ℂ :=
  powerSeries (weightedCoefficient t) q / powerSeries (thetaCoefficient t) q +
    (if t = 1 then 0 else 1 / 4)

private theorem pad_sum_sound {box : Rectangle} {truncated expected : ℂ}
    (mem : box.Contains truncated) (tail : ‖expected - truncated‖ ≤ 1 / (10 : ℝ) ^ 23) :
    (box.add thetaPad).Contains expected :=
  (add_sub_cancel truncated expected) ▸ Rectangle.add_sound mem (thetaPad_sound tail)

private theorem thetaRatioStage_sound (t : ℕ) (sums : ThetaPartialBox) {out : Rectangle}
    {ν δ : ℂ} (num : (sums.numerator.add thetaPad).Contains ν)
    (den : (sums.denominator.add thetaPad).Contains δ)
    (accepted : thetaRatioStage t sums = .ok out) :
    out.Contains (ν / δ + (if t = 1 then 0 else 1 / 4)) := by
  unfold thetaRatioStage at accepted
  split at accepted
  next msg bad => contradiction
  next ratio good =>
    have div := Rectangle.divide_sound num den good
    rw [← Except.ok.inj accepted]
    apply Rectangle.add_sound div
    split
    · simpa only [Int.cast_zero] using realInt_sound 0
    · simpa only [Int.cast_one, Int.cast_ofNat] using Rectangle.real_sound 1 4 (by decide)

attribute [local irreducible] thetaPartialBox

/-- Soundness of the actual theta quotient operation. Both padded partial
sums enclose their genuine infinite series. -/
theorem thetaRatioBox_sound (t : ℕ) {qbox out : Rectangle} {q : ℂ}
    (mem : qbox.Contains q) (hq : ‖q‖ ≤ nomeRadius)
    (accepted : thetaRatioBox t qbox = .ok out) : out.Contains (thetaRatio t q) := by
  obtain ⟨num, den, _⟩ := thetaPartialBox_sound t 43 (by decide) mem
  exact thetaRatioStage_sound t (thetaPartialBox t qbox 43)
    (pad_sum_sound num (weightedError t hq)) (pad_sum_sound den (unweightedError t hq)) accepted

end
/-! ## The two geometric derivative factors and complete sample formula -/

def alphaBox (t : ℕ) : Except String Rectangle :=
  match realDivide ((RealBox.rational (caseSign t)).mul lengthBox) piBox with
  | .error msg => .error msg
  | .ok scalar => .ok (Rectangle.ii.neg.mul (embedReal scalar))

/-- `-2 i sqrt(6) alpha u / ((u-i)(u-i))`, with the exact reassociation
and denominator test from line 145 of the checker. -/
def derivativeBox (alpha u : Rectangle) : Except String Rectangle :=
  let numerator := ((((Rectangle.real 2).neg.mul Rectangle.ii).mul (embedReal rootSixBox)).mul alpha).mul u
  let d := u.sub Rectangle.ii
  numerator.divide (d.mul d)

/-- `alpha (1-2u/(u-i))`, line 146 of the checker. -/
def logRateBox (alpha u : Rectangle) : Except String Rectangle :=
  match ((Rectangle.real 2).mul u).divide (u.sub Rectangle.ii) with
  | .error msg => .error msg
  | .ok ratio => .ok (alpha.mul ((Rectangle.real 1).sub ratio))

def combineDBox (derivative rate theta : Rectangle) : Rectangle :=
  let correction := (((Rectangle.real 4).mul derivative).mul Rectangle.ii).mul (embedReal piBox)
  rate.add (correction.mul theta)

structure GeometryBoxes where
  derivative : Rectangle
  rate : Rectangle
  nome : Rectangle
  deriving Repr

def geometryBoxes (t : ℕ) (j : ℤ) : Except String GeometryBoxes :=
  match alphaBox t with
  | .error msg => .error msg
  | .ok alpha =>
    match sampleU t j with
    | .error msg => .error msg
    | .ok u =>
      match sampleTau u with
      | .error msg => .error msg
      | .ok tau =>
        match derivativeBox alpha u with
        | .error msg => .error msg
        | .ok derivative =>
          match logRateBox alpha u with
          | .error msg => .error msg
          | .ok rate =>
            match sampleNome tau with
            | .error msg => .error msg
            | .ok nome => .ok ⟨derivative, rate, nome⟩

/-- The original `sample(t, theta)` calculation at theta=2*pi*j/24. -/
def sampleDBox (t : ℕ) (j : ℤ) : Except String Rectangle :=
  match geometryBoxes t j with
  | .error msg => .error msg
  | .ok geometry =>
    if nomeShort geometry.nome then
      match thetaRatioBox t geometry.nome with
      | .error msg => .error msg
      | .ok theta => .ok (combineDBox geometry.derivative geometry.rate theta)
    else .error "sample nome is not below 0.23"

noncomputable section

private theorem positiveRealDiv_sound {a b out : RealBox} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) (accepted : realDivide a b = .ok out) :
    out.Contains (x / y) := by
  unfold realDivide at accepted
  split at accepted
  next positive =>
    rw [← Except.ok.inj accepted, div_eq_mul_inv]
    exact RealBox.mul_sound hx (RealBox.invPositive_sound hy positive)
  next bad => contradiction

theorem alphaBox_sound (t : ℕ) {ell : ℝ} (lengthMem : lengthBox.Contains ell)
    {out : Rectangle} (accepted : alphaBox t = .ok out) :
    out.Contains (exactAlpha t ell) := by
  unfold alphaBox at accepted
  split at accepted
  next msg bad => contradiction
  next scalar acceptedScalar =>
    have sign : (RealBox.rational (caseSign t)).Contains (caseSign t : ℝ) := by
      simpa only [Int.cast_one, div_one] using RealBox.rational_sound (caseSign t) 1 (by decide)
    have scalarMem := positiveRealDiv_sound (RealBox.mul_sound sign lengthMem) piBox_sound acceptedScalar
    rw [← Except.ok.inj accepted]
    exact Rectangle.mul_sound (Rectangle.neg_sound Rectangle.ii_sound) (realEmbed_sound scalarMem)

def exactDerivative (alpha u : ℂ) : ℂ :=
  -2 * Complex.I * (Real.sqrt 6 : ℂ) * alpha * u / ((u - Complex.I) * (u - Complex.I))

def exactLogRate (alpha u : ℂ) : ℂ := alpha * (1 - 2 * u / (u - Complex.I))

def exactSampleD (t : ℕ) (ell : ℝ) (j : ℤ) : ℂ :=
  let alpha := exactAlpha t ell
  let u := exactU t ell j
  exactLogRate alpha u +
    4 * exactDerivative alpha u * Complex.I * (Real.pi : ℂ) *
      thetaRatio t (exactNome (exactTau u))

private theorem realOne_sound : (Rectangle.real 1).Contains 1 := by
  simpa only [Int.cast_one] using realInt_sound 1

private theorem realTwo_sound : (Rectangle.real 2).Contains 2 := by
  simpa only [Int.cast_ofNat] using realInt_sound 2

private theorem realFour_sound : (Rectangle.real 4).Contains 4 := by
  simpa only [Int.cast_ofNat] using realInt_sound 4

theorem derivativeBox_sound {a u out : Rectangle} {az uz : ℂ}
    (alpha : a.Contains az) (coordinate : u.Contains uz)
    (accepted : derivativeBox a u = .ok out) : out.Contains (exactDerivative az uz) := by
  let numerator := ((((Rectangle.real 2).neg.mul Rectangle.ii).mul (embedReal rootSixBox)).mul a).mul u
  let difference := u.sub Rectangle.ii
  have num : numerator.Contains (-2 * Complex.I * (Real.sqrt 6 : ℂ) * az * uz) :=
    Rectangle.mul_sound (Rectangle.mul_sound (Rectangle.mul_sound (Rectangle.mul_sound
      (Rectangle.neg_sound realTwo_sound) Rectangle.ii_sound)
      (realEmbed_sound rootSixBox_sound)) alpha) coordinate
  have den : difference.Contains (uz - Complex.I) := Rectangle.sub_sound coordinate Rectangle.ii_sound
  exact Rectangle.divide_sound num (Rectangle.mul_sound den den) accepted

theorem logRateBox_sound {a u out : Rectangle} {az uz : ℂ}
    (alpha : a.Contains az) (coordinate : u.Contains uz)
    (accepted : logRateBox a u = .ok out) : out.Contains (exactLogRate az uz) := by
  unfold logRateBox at accepted
  split at accepted
  next msg bad => contradiction
  next ratio good =>
    have upper := Rectangle.mul_sound realTwo_sound coordinate
    have lower := Rectangle.sub_sound coordinate Rectangle.ii_sound
    have ratioMem := Rectangle.divide_sound upper lower good
    rw [← Except.ok.inj accepted]
    exact Rectangle.mul_sound alpha (Rectangle.sub_sound realOne_sound ratioMem)

private theorem combineDBox_sound {derivative rate theta : Rectangle} {d r x : ℂ}
    (dMem : derivative.Contains d) (rMem : rate.Contains r) (thetaMem : theta.Contains x) :
    (combineDBox derivative rate theta).Contains (r + 4 * d * Complex.I * (Real.pi : ℂ) * x) :=
  Rectangle.add_sound rMem (Rectangle.mul_sound (Rectangle.mul_sound
    (Rectangle.mul_sound (Rectangle.mul_sound realFour_sound dMem) Rectangle.ii_sound)
    (realEmbed_sound piBox_sound)) thetaMem)

theorem geometryBoxes_sound (t : ℕ) (j : ℤ) {ell : ℝ} (lengthMem : lengthBox.Contains ell)
    {out : GeometryBoxes} (accepted : geometryBoxes t j = .ok out) :
    out.derivative.Contains (exactDerivative (exactAlpha t ell) (exactU t ell j)) ∧
    out.rate.Contains (exactLogRate (exactAlpha t ell) (exactU t ell j)) ∧
    out.nome.Contains (exactNome (exactTau (exactU t ell j))) := by
  unfold geometryBoxes at accepted
  split at accepted
  next msg bad => contradiction
  next alpha alphaOk =>
    split at accepted
    next msg bad => contradiction
    next u uOk =>
      split at accepted
      next msg bad => contradiction
      next tau tauOk =>
        split at accepted
        next msg bad => contradiction
        next derivative derivativeOk =>
          split at accepted
          next msg bad => contradiction
          next rate rateOk =>
            split at accepted
            next msg bad => contradiction
            next nome nomeOk =>
              have ha := alphaBox_sound t lengthMem alphaOk
              have hu := sampleU_sound t j lengthMem uOk
              rw [← Except.ok.inj accepted]
              exact ⟨derivativeBox_sound ha hu derivativeOk, logRateBox_sound ha hu rateOk,
                sampleNome_sound (sampleTau_sound hu tauOk) nomeOk⟩

/-- The original sample's returned rectangle encloses the full
theta-series sample formula. The only analytic parameter here is the
nonnegative solution of cosh(ell)=5, with its length bracket consumed from
the accepted earlier executable check. -/
theorem sampleDBox_sound (t : ℕ) (j : ℤ) {ell : ℝ} (ellNonneg : 0 ≤ ell)
    (ellValue : Real.cosh ell = 5) (lengthAccepted : checkLengthBracket = .ok true)
    {out : Rectangle} (accepted : sampleDBox t j = .ok out) :
    out.Contains (exactSampleD t ell j) := by
  unfold sampleDBox at accepted
  split at accepted
  next msg bad => contradiction
  next geometry geoOk =>
    split at accepted
    next qGood =>
      split at accepted
      next msg bad => contradiction
      next theta thetaOk =>
        obtain ⟨hd, hr, hq⟩ := geometryBoxes_sound t j
          (lengthBox_sound ellNonneg ellValue lengthAccepted) geoOk
        have hNome := nomeShort_sound hq qGood
        have ht := thetaRatioBox_sound t hq hNome.le thetaOk
        rw [← Except.ok.inj accepted]
        exact combineDBox_sound hd hr ht
    next bad => contradiction

/-! ### Identify the two algebraic factors with the derivatives of the modular parameter -/

def tauCurve (alpha v : ℂ) : ℂ := exactTau (Complex.exp (alpha * v))

private theorem uCurve_hasDerivAt (alpha v : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp (alpha * w)) (alpha * Complex.exp (alpha * v)) v := by
  simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id v).const_mul alpha).cexp

/-- The first simulated derivative factor is the actual derivative of the
Möbius parameter in (4), wherever its denominator is nonzero. -/
theorem tauCurve_hasDerivAt (alpha v : ℂ)
    (domain : Complex.exp (alpha * v) - Complex.I ≠ 0) :
    HasDerivAt (tauCurve alpha) (exactDerivative alpha (Complex.exp (alpha * v))) v := by
  have u := uCurve_hasDerivAt alpha v
  have fraction := (u.add_const Complex.I).div (u.sub_const Complex.I) domain
  have h := (fraction.const_mul (Real.sqrt 6 : ℂ)).const_add 3
  convert h using 1
  · funext x
    simp only [tauCurve, exactTau, Pi.div_apply, mul_div_assoc]
  · unfold exactDerivative
    rw [pow_two]
    ring

theorem tauPrimeCurve_hasDerivAt (alpha v : ℂ)
    (domain : Complex.exp (alpha * v) - Complex.I ≠ 0) :
    HasDerivAt (fun w : ℂ => exactDerivative alpha (Complex.exp (alpha * w)))
      (exactDerivative alpha (Complex.exp (alpha * v)) *
        exactLogRate alpha (Complex.exp (alpha * v))) v := by
  let c : ℂ := -2 * Complex.I * (Real.sqrt 6 : ℂ) * alpha
  have u := uCurve_hasDerivAt alpha v
  have d := u.sub_const Complex.I
  have dd := d.mul d
  have numerator := u.const_mul c
  have h := numerator.div dd (mul_ne_zero domain domain)
  convert h using 1
  · rfl
  · simp only [exactDerivative, exactLogRate, c, Pi.mul_apply]
    field_simp [domain]
    ring

/-- The second simulated factor is tau''/tau', without an extra sign or
factor of i*pi. The latter factor belongs to the theta logarithmic derivative. -/
theorem exactLogRate_eq_logDeriv_tauPrime (alpha v : ℂ) (alphaNonzero : alpha ≠ 0)
    (domain : Complex.exp (alpha * v) - Complex.I ≠ 0) :
    deriv (fun w : ℂ => exactDerivative alpha (Complex.exp (alpha * w))) v /
      deriv (tauCurve alpha) v = exactLogRate alpha (Complex.exp (alpha * v)) := by
  have first := (tauCurve_hasDerivAt alpha v domain).deriv
  have second := (tauPrimeCurve_hasDerivAt alpha v domain).deriv
  have sqrtPos : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have sqrtNonzero : (Real.sqrt 6 : ℂ) ≠ 0 := by exact_mod_cast sqrtPos.ne'
  have derivativeNonzero : exactDerivative alpha (Complex.exp (alpha * v)) ≠ 0 := by
    unfold exactDerivative
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) Complex.I_ne_zero) sqrtNonzero) alphaNonzero)
      (Complex.exp_ne_zero _)) (mul_ne_zero domain domain)
  rw [first, second, mul_comm (exactDerivative alpha (Complex.exp (alpha * v))),
    mul_div_cancel_right₀ _ derivativeNonzero]


private theorem exactAlpha_ne_zero_of_cosh (t : ℕ) {ell : ℝ} (value : Real.cosh ell = 5) :
    exactAlpha t ell ≠ 0 := by
  have ellNe : ell ≠ 0 := by
    intro zero
    norm_num [zero, Real.cosh_zero] at value
  have signNe : caseSign t ≠ 0 := by
    by_cases first : t = 1 <;> simp [caseSign, first]
  have scalarNe : ((caseSign t : ℝ) * ell / Real.pi) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by exact_mod_cast signNe) ellNe) Real.pi_ne_zero
  unfold exactAlpha
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast scalarNe)

private theorem exactU_ne_I (t : ℕ) (ell : ℝ) (j : ℤ) : exactU t ell j ≠ Complex.I := by
  let a : ℝ := (caseSign t : ℝ) * ell / Real.pi
  have hMul : -Complex.I * (a : ℂ) * Complex.I * (angle j : ℂ) =
      ((a * angle j : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    calc
      _ = -(Complex.I * Complex.I) * (a : ℂ) * (angle j : ℂ) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]
  have realU : exactU t ell j = (Real.exp (a * angle j) : ℂ) := by
    change Complex.exp (-Complex.I * (a : ℂ) * Complex.I * (angle j : ℂ)) = _
    rw [hMul, Complex.ofReal_exp]
  intro bad
  have imaginary := congrArg Complex.im bad
  simp only [realU, Complex.ofReal_im, Complex.I_im, zero_ne_one] at imaginary

/-- The logarithmic derivative identity applies at each actual sample
angle, with both necessary nonvanishing conditions discharged. -/
theorem sample_logRate_eq_deriv (t : ℕ) (j : ℤ) {ell : ℝ} (value : Real.cosh ell = 5) :
    deriv (fun w : ℂ => exactDerivative (exactAlpha t ell)
        (Complex.exp (exactAlpha t ell * w))) (Complex.I * (angle j : ℂ)) /
      deriv (tauCurve (exactAlpha t ell)) (Complex.I * (angle j : ℂ)) =
        exactLogRate (exactAlpha t ell) (exactU t ell j) := by
  let alpha := exactAlpha t ell
  let v := Complex.I * (angle j : ℂ)
  have uEq : Complex.exp (alpha * v) = exactU t ell j := by
    unfold exactU alpha v
    rw [mul_assoc]
  have domain : Complex.exp (alpha * v) - Complex.I ≠ 0 := by
    rw [uEq]
    exact sub_ne_zero.mpr (exactU_ne_I t ell j)
  have h := exactLogRate_eq_logDeriv_tauPrime alpha v (exactAlpha_ne_zero_of_cosh t value) domain
  rw [uEq] at h
  exact h


end

end KiwiLean.R400.SampleD
