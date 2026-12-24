module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R400: exact residue-moment margins

The estimates below close the finite moment contradictions in §4 of the
Goldberg proof, given the normalized moment identities and the amplitude and
remainder bounds from (7). They do not derive the
winding, the Fourier estimates, or the moment identities from a holomorphic map.
-/

namespace KiwiLean.R400

noncomputable section

/-- A controlled multiplier stays close to one after applying a small
exponential perturbation. The final bound is a rational expression in the
two input bounds. -/
theorem exponentialPerturbationDefect {base remainder : ℂ} {bound radius : ℝ}
    (boundNonneg : 0 ≤ bound) (radiusNonneg : 0 ≤ radius) (radiusSmall : radius < 1)
    (model : ‖base - 1‖ ≤ bound) (tail : ‖remainder‖ ≤ radius) :
    ‖base * Complex.exp (-remainder) - 1‖ ≤ (1 + bound) / (1 - radius) - 1 := by
  have exponentialBound : Real.exp ‖-remainder‖ ≤ 1 / (1 - radius) :=
    (Real.exp_le_exp.mpr (by simpa only [norm_neg] using tail)).trans
      (Real.exp_bound_div_one_sub_of_interval radiusNonneg radiusSmall)
  have sizeBound : ‖Complex.exp (-remainder)‖ ≤ 1 / (1 - radius) :=
    (Complex.norm_exp_le_exp_norm _).trans exponentialBound
  have changeBound : ‖Complex.exp (-remainder) - 1‖ ≤ 1 / (1 - radius) - 1 := by
    have Taylor := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (-remainder) 1
    have firstOrder : ‖Complex.exp (-remainder) - 1‖ ≤ Real.exp ‖-remainder‖ - 1 := by
      simpa using Taylor
    exact firstOrder.trans (sub_le_sub_right exponentialBound 1)
  have split :
      base * Complex.exp (-remainder) - 1 =
        (base - 1) * Complex.exp (-remainder) + (Complex.exp (-remainder) - 1) := by
    ring
  calc
    ‖base * Complex.exp (-remainder) - 1‖
        ≤ ‖base - 1‖ * ‖Complex.exp (-remainder)‖ + ‖Complex.exp (-remainder) - 1‖ := by
          rw [split, ← Complex.norm_mul]
          exact norm_add_le _ _
    _ ≤ bound * (1 / (1 - radius)) + (1 / (1 - radius) - 1) :=
      add_le_add (mul_le_mul model sizeBound (norm_nonneg _) boundNonneg) changeBound
    _ = (1 + bound) / (1 - radius) - 1 := by ring

/-- The t = 1 margin: 0.21 + 0.025 is 47/200, and the final rational bound
47/153 is strictly less than 1/2. -/
theorem oneMomentDefectMargin {remainder : ℂ} (small : ‖remainder‖ ≤ 47 / 200) :
    ‖Complex.exp (-remainder) - 1‖ ≤ 47 / 153 := by
  have bound := exponentialPerturbationDefect (base := 1) (bound := 0)
    (radius := 47 / 200) (by norm_num) (by norm_num) (by norm_num) (by simp) small
  norm_num at bound ⊢
  exact bound

/-- The t = 2 margin: the model defect is at most 0.166 and the perturbation
at most 0.025. The exact combined bound 191/975 is less than 1/5. -/
theorem twoMomentDefectMargin {base remainder : ℂ} (model : ‖base - 1‖ ≤ 83 / 500)
    (small : ‖remainder‖ ≤ 1 / 40) :
    ‖base * Complex.exp (-remainder) - 1‖ ≤ 191 / 975 := by
  have bound := exponentialPerturbationDefect
    (by norm_num) (by norm_num) (by norm_num) model small
  norm_num at bound ⊢
  exact bound

/-! The first-harmonic approximant in the t = 2 case. -/

/-- Coefficient of the linear trial polynomial in §4. -/
def correctionCoefficient (x : ℝ) : ℝ := x * (1 + x ^ 2 / 6) / (1 + x ^ 2 / 2)

private theorem correction_denominator (x : ℝ) :
    correctionCoefficient x * (1 + x ^ 2 / 2) = x * (1 + x ^ 2 / 6) := by
  unfold correctionCoefficient
  rw [div_mul_cancel₀ _ (by positivity)]

theorem correction_between {x : ℝ} (nonneg : 0 ≤ x) (small : x ≤ 1) :
    x / 2 ≤ correctionCoefficient x ∧ correctionCoefficient x ≤ x := by
  have denominator : 0 < 1 + x ^ 2 / 2 := by positivity
  have cube : 0 ≤ x ^ 3 := pow_nonneg nonneg _
  have cubeBound : x ^ 3 ≤ x := by
    calc
      x ^ 3 = x * x ^ 2 := by ring
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ nonneg small) nonneg
      _ = x := mul_one _
  unfold correctionCoefficient
  exact ⟨(le_div_iff₀ denominator).2 (by nlinarith only [cubeBound, nonneg]),
    (div_le_iff₀ denominator).2 (by nlinarith only [cube])⟩

private theorem firstDifference_formula (x : ℝ) :
    x - correctionCoefficient x = x ^ 3 / (3 * (1 + x ^ 2 / 2)) := by
  have denominator : (1 + x ^ 2 / 2 : ℝ) ≠ 0 := by positivity
  unfold correctionCoefficient
  field_simp [denominator]
  ring

private theorem secondDifference_formula (x : ℝ) :
    x * correctionCoefficient x - x ^ 2 / 2 =
      x ^ 2 * (1 / 2 - x ^ 2 / 12) / (1 + x ^ 2 / 2) := by
  have denominator : (1 + x ^ 2 / 2 : ℝ) ≠ 0 := by positivity
  unfold correctionCoefficient
  field_simp [denominator]
  ring

private theorem firstDifference_mono {x u : ℝ} (nonneg : 0 ≤ x) (leUpper : x ≤ u) :
    x - correctionCoefficient x ≤ u - correctionCoefficient u := by
  have upperNonneg := nonneg.trans leUpper
  rw [firstDifference_formula, firstDifference_formula, div_le_div_iff₀ (by positivity) (by positivity)]
  have factor : 0 ≤ (u - x) * (3 * (u ^ 2 + u * x + x ^ 2) + 3 / 2 * u ^ 2 * x ^ 2) :=
    mul_nonneg (sub_nonneg.mpr leUpper) (by positivity)
  nlinarith only [factor]

private theorem secondDifference_mono {x u : ℝ} (nonneg : 0 ≤ x) (leUpper : x ≤ u)
    (upperSmall : u ≤ 1) :
    x * correctionCoefficient x - x ^ 2 / 2 ≤ u * correctionCoefficient u - u ^ 2 / 2 := by
  have upperNonneg := nonneg.trans leUpper
  have xSmall := leUpper.trans upperSmall
  have xSquare : x ^ 2 ≤ 1 := pow_le_one₀ nonneg xSmall
  have uSquare : u ^ 2 ≤ 1 := pow_le_one₀ upperNonneg upperSmall
  have productSq : u ^ 2 * x ^ 2 ≤ 1 := by
    simpa only [one_mul] using mul_le_mul uSquare xSquare (sq_nonneg _) zero_le_one
  have difference : 0 ≤ u ^ 2 - x ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ nonneg leUpper _)
  have factor : 0 ≤ (u ^ 2 - x ^ 2) * (1 / 2 - (u ^ 2 + x ^ 2) / 12 - u ^ 2 * x ^ 2 / 24) :=
    mul_nonneg difference (by linarith)
  rw [secondDifference_formula, secondDifference_formula, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [factor]

/-- The two real coefficients of the rotated cubic have enough joint margin.
This is the exact rational square comparison from §4, with monotonicity on
the full real interval rather than a numerical sample at isolated points. -/
theorem firstThreeCoefficientMargin {x : ℝ} (nonneg : 0 ≤ x) (small : x ≤ 27 / 50) :
    4 * (x - correctionCoefficient x) ^ 2 +
      (x * correctionCoefficient x - x ^ 2 / 2) ^ 2 < (153 / 1000 : ℝ) ^ 2 := by
  obtain ⟨lower, upper⟩ := correction_between nonneg (small.trans (by norm_num))
  have firstNonneg : 0 ≤ x - correctionCoefficient x := sub_nonneg.mpr upper
  have secondNonneg : 0 ≤ x * correctionCoefficient x - x ^ 2 / 2 := by
    have productLe := mul_le_mul_of_nonneg_left lower nonneg
    nlinarith only [productLe]
  have firstLe := firstDifference_mono nonneg small
  have secondLe := secondDifference_mono nonneg small (by norm_num)
  calc
    _ ≤ 4 * (27 / 50 - correctionCoefficient (27 / 50)) ^ 2 +
          ((27 / 50) * correctionCoefficient (27 / 50) - (27 / 50 : ℝ) ^ 2 / 2) ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ firstNonneg firstLe 2) (by norm_num))
        (pow_le_pow_left₀ secondNonneg secondLe 2)
    _ < _ := by norm_num [correctionCoefficient]

/-- The first and third coefficients have the same size and opposite signs. -/
def cubicPart (a b : ℝ) (z : ℂ) : ℂ :=
  -(a : ℂ) * z - (b : ℂ) * z ^ 2 + (a : ℂ) * z ^ 3

private theorem cubicPart_onCircle {a b cap : ℝ} (capNonneg : 0 ≤ cap)
    (squareBound : 4 * a ^ 2 + b ^ 2 ≤ cap ^ 2) {z : ℂ} (onCircle : ‖z‖ = 1) :
    ‖cubicPart a b z‖ ≤ cap := by
  let inner := (a : ℂ) * (z - (starRingEnd ℂ) z) - (b : ℂ)
  have conjPair : z * (starRingEnd ℂ) z = 1 := by
    simpa only [onCircle, one_pow, Complex.ofReal_one] using Complex.mul_conj' z
  have squareConj : z ^ 2 * (starRingEnd ℂ) z = z := by
    rw [pow_two, mul_assoc, conjPair, mul_one]
  have factor : cubicPart a b z = z ^ 2 * inner := by
    unfold cubicPart inner
    calc
      _ = (a : ℂ) * z ^ 3 - (a : ℂ) * (z ^ 2 * (starRingEnd ℂ) z) - (b : ℂ) * z ^ 2 := by
        rw [squareConj]
        ring
      _ = _ := by ring
  have innerRe : inner.re = -b := by simp [inner, Complex.mul_re]
  have innerIm : inner.im = 2 * a * z.im := by
    simp [inner, Complex.mul_im]
    ring
  have imSmall : z.im ^ 2 ≤ 1 := by
    have imAbs : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans_eq onCircle
    simpa using pow_le_pow_left₀ (abs_nonneg z.im) imAbs 2
  have innerSquare : ‖inner‖ ^ 2 = b ^ 2 + 4 * a ^ 2 * z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, innerRe, innerIm]
    ring
  have imagBound := mul_le_mul_of_nonneg_left imSmall (show 0 ≤ 4 * a ^ 2 by positivity)
  have normBound : ‖inner‖ ≤ cap := by
    apply (sq_le_sq₀ (norm_nonneg inner) capNonneg).mp
    calc
      _ = _ := innerSquare
      _ ≤ 4 * a ^ 2 + b ^ 2 := by linarith
      _ ≤ _ := squareBound
  rw [factor, Complex.norm_mul, Complex.norm_pow, onCircle, one_pow, one_mul]
  exact normBound

/-- On the boundary, divide out the unit factor z²: the middle coefficient
is real and the first and third combine into a purely imaginary term.
The maximum modulus principle transfers that joint estimate to the disk. -/
theorem cubicPart_onDisk {a b cap : ℝ} (capNonneg : 0 ≤ cap)
    (squareBound : 4 * a ^ 2 + b ^ 2 ≤ cap ^ 2) {z : ℂ} (inDisk : ‖z‖ ≤ 1) :
    ‖cubicPart a b z‖ ≤ cap := by
  have polynomial : Differentiable ℂ (cubicPart a b) := by
    unfold cubicPart
    fun_prop
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.closedBall (0 : ℂ) 1) Metric.isBounded_closedBall polynomial.diffContOnCl
  · intro w boundary
    have onSphere := Metric.frontier_closedBall_subset_sphere boundary
    exact cubicPart_onCircle capNonneg squareBound (by simpa [Metric.mem_sphere] using onSphere)
  · apply subset_closure
    simpa [Metric.mem_closedBall] using inDisk

def expTruncation (u : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, u ^ j / (j.factorial : ℂ)

private theorem expTruncation_five (u : ℂ) :
    expTruncation u 5 = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by
  norm_num [expTruncation, Finset.sum_range_succ, Nat.factorial_succ]

private theorem expTruncation_six (u : ℂ) :
    expTruncation u 6 = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 := by
  norm_num [expTruncation, Finset.sum_range_succ, Nat.factorial_succ]

def fourthCoefficient (x : ℝ) : ℝ := x ^ 4 / 24 - correctionCoefficient x * x ^ 3 / 6

def fifthCoefficient (x : ℝ) : ℝ := -x ^ 5 / 120 + correctionCoefficient x * x ^ 4 / 24

private theorem highCoefficientBounds {x : ℝ} (nonneg : 0 ≤ x) (small : x ≤ 1) :
    |fourthCoefficient x| ≤ 3 * x ^ 4 / 24 ∧ |fifthCoefficient x| ≤ 4 * x ^ 5 / 120 := by
  let y := correctionCoefficient x
  obtain ⟨lower, upper⟩ := correction_between nonneg small
  have fourthFact : fourthCoefficient x = x ^ 3 * (x - 4 * y) / 24 := by
    simp only [fourthCoefficient, y]
    ring
  have fifthFact : fifthCoefficient x = x ^ 4 * (5 * y - x) / 120 := by
    simp only [fifthCoefficient, y]
    ring
  constructor
  · have sign : x - 4 * y ≤ 0 := by dsimp [y]; linarith
    have size : -(x - 4 * y) ≤ 3 * x := by dsimp [y]; linarith
    calc
      |fourthCoefficient x| = x ^ 3 * (-(x - 4 * y)) / 24 := by
        rw [fourthFact, abs_div, abs_mul, abs_of_nonneg (pow_nonneg nonneg _), abs_of_nonpos sign]
        norm_num
      _ ≤ x ^ 3 * (3 * x) / 24 := by gcongr
      _ = _ := by ring
  · have sign : 0 ≤ 5 * y - x := by dsimp [y]; linarith
    have size : 5 * y - x ≤ 4 * x := by dsimp [y]; linarith
    calc
      |fifthCoefficient x| = x ^ 4 * (5 * y - x) / 120 := by
        rw [fifthFact, abs_div, abs_mul, abs_of_nonneg (pow_nonneg nonneg _), abs_of_nonneg sign]
        norm_num
      _ ≤ x ^ 4 * (4 * x) / 120 := by gcongr
      _ = _ := by ring

/-- Write out the first five coefficients of the approximation. The third is
exactly the negative of the first because of the choice of the linear term. -/
private theorem polynomialPartIdentity (x : ℝ) (z : ℂ) :
    expTruncation (-((x : ℂ) * z)) 6 +
          (correctionCoefficient x : ℂ) * z * expTruncation (-((x : ℂ) * z)) 5 - 1 =
      cubicPart (x - correctionCoefficient x) (x * correctionCoefficient x - x ^ 2 / 2) z +
        (fourthCoefficient x : ℂ) * z ^ 4 + (fifthCoefficient x : ℂ) * z ^ 5 := by
  have thirdReal : correctionCoefficient x * x ^ 2 / 2 - x ^ 3 / 6 = x - correctionCoefficient x := by
    nlinarith only [correction_denominator x]
  have third : (correctionCoefficient x : ℂ) * (x : ℂ) ^ 2 / 2 - (x : ℂ) ^ 3 / 6 =
      (x : ℂ) - (correctionCoefficient x : ℂ) := by exact_mod_cast thirdReal
  rw [expTruncation_six, expTruncation_five]
  unfold cubicPart fourthCoefficient fifthCoefficient
  push_cast
  linear_combination z ^ 3 * third

private theorem truncationError {u : ℂ} {radius : ℝ} (inside : ‖u‖ ≤ radius)
    (radiusSmall : radius ≤ 1) {n : ℕ} (positive : 0 < n) :
    ‖Complex.exp u - expTruncation u n‖ ≤
      radius ^ n * ((n.succ : ℝ) * (n.factorial * n : ℝ)⁻¹) :=
  (Complex.exp_bound (inside.trans radiusSmall) positive).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg u) inside _) (by positivity))

/-- The actual first-harmonic approximant in §4 is within 0.166 of one on
the closed unit disk, for every first Fourier amplitude at most 0.54.
The part after the cubic is bounded using two finite Taylor truncations
and explicit remainder estimates. -/
theorem firstHarmonicApproximation {x : ℝ} (nonneg : 0 ≤ x) (small : x ≤ 27 / 50)
    {z : ℂ} (inDisk : ‖z‖ ≤ 1) :
    ‖(1 + (correctionCoefficient x : ℂ) * z) * Complex.exp (-((x : ℂ) * z)) - 1‖
      ≤ 83 / 500 := by
  let radius : ℝ := 27 / 50
  let u := -((x : ℂ) * z)
  let α := (correctionCoefficient x : ℂ) * z
  let head := cubicPart (x - correctionCoefficient x) (x * correctionCoefficient x - x ^ 2 / 2) z
  let r6 := Complex.exp u - expTruncation u 6
  let r5 := Complex.exp u - expTruncation u 5
  have xSmall : x ≤ 1 := small.trans (by norm_num)
  have radiusSmall : radius ≤ 1 := by norm_num [radius]
  have productBound {v : ℝ} (vNonneg : 0 ≤ v) (vSmall : v ≤ radius) :
      ‖(v : ℂ) * z‖ ≤ radius := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vNonneg]
    exact (mul_le_of_le_one_right vNonneg inDisk).trans vSmall
  have uBound : ‖u‖ ≤ radius := by
    simpa only [u, norm_neg] using productBound nonneg small
  obtain ⟨correctionLower, correctionUpper⟩ := correction_between nonneg xSmall
  have αBound : ‖α‖ ≤ radius :=
    productBound ((by positivity : 0 ≤ x / 2).trans correctionLower) (correctionUpper.trans small)
  have headBound : ‖head‖ ≤ 153 / 1000 :=
    cubicPart_onDisk (by norm_num) (firstThreeCoefficientMargin nonneg small).le inDisk
  obtain ⟨fourthBound, fifthBound⟩ := highCoefficientBounds nonneg xSmall
  have monomialBound (v : ℝ) (n : ℕ) : ‖(v : ℂ) * z ^ n‖ ≤ |v| := by
    rw [Complex.norm_mul, Complex.norm_real, Complex.norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) inDisk)
  have term4 : ‖(fourthCoefficient x : ℂ) * z ^ 4‖ ≤ 3 * radius ^ 4 / 24 := by
    refine (monomialBound _ _).trans (fourthBound.trans ?_)
    gcongr
  have term5 : ‖(fifthCoefficient x : ℂ) * z ^ 5‖ ≤ 4 * radius ^ 5 / 120 := by
    refine (monomialBound _ _).trans (fifthBound.trans ?_)
    gcongr
  have r6Bound : ‖r6‖ ≤ radius ^ 6 * (7 / 4320) := by
    have estimate := truncationError uBound radiusSmall (n := 6) (by decide)
    norm_num [Nat.factorial_succ] at estimate
    change ‖Complex.exp u - expTruncation u 6‖ ≤ _
    convert estimate using 1
    norm_num
  have r5Bound : ‖r5‖ ≤ radius ^ 5 * (1 / 100) := by
    have estimate := truncationError uBound radiusSmall (n := 5) (by decide)
    norm_num [Nat.factorial_succ] at estimate
    change ‖Complex.exp u - expTruncation u 5‖ ≤ _
    convert estimate using 1
    norm_num
  have rearrange : (1 + α) * Complex.exp u - 1 =
      head + ((fourthCoefficient x : ℂ) * z ^ 4 + (fifthCoefficient x : ℂ) * z ^ 5
        + (r6 + α * r5)) := by
    have polynomial := polynomialPartIdentity x z
    change expTruncation u 6 + α * expTruncation u 5 - 1 = _ at polynomial
    calc
      _ = (expTruncation u 6 + α * expTruncation u 5 - 1) + (r6 + α * r5) := by
        dsimp [r6, r5]
        ring
      _ = _ := by rw [polynomial]; dsimp [head]; ring
  change ‖(1 + α) * Complex.exp u - 1‖ ≤ _
  rw [rearrange]
  calc
    _ ≤ ‖head‖ + ((‖(fourthCoefficient x : ℂ) * z ^ 4‖ + ‖(fifthCoefficient x : ℂ) * z ^ 5‖) +
        (‖r6‖ + ‖α‖ * ‖r5‖)) := by
      rw [← Complex.norm_mul]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))))
    _ ≤ 153 / 1000 + ((3 * radius ^ 4 / 24 + 4 * radius ^ 5 / 120) +
        (radius ^ 6 * (7 / 4320) + radius * (radius ^ 5 * (1 / 100)))) :=
      add_le_add headBound (add_le_add (add_le_add term4 term5)
        (add_le_add r6Bound (mul_le_mul αBound r5Bound (norm_nonneg _) (by positivity))))
    _ ≤ _ := by norm_num [radius]

section FiniteMoments

variable {ι : Type*} [Fintype ι]

/-- Sum of the absolute multiplicities of the signed integer residues. -/
def totalResidueMass (σ : ι → ℤ) : ℝ := ∑ i, ((σ i).natAbs : ℝ)

/-- Absolute value of the sum of the signed integer residues. -/
def netResidueMass (σ : ι → ℤ) : ℝ := ((∑ i, σ i).natAbs : ℝ)

private theorem norm_intCast_eq_natAbs (n : ℤ) : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
  rw [Complex.norm_intCast]
  simpa only [Int.cast_abs, Int.cast_natCast] using congrArg (fun m : ℤ => (m : ℝ)) (Int.abs_eq_natAbs n)

/-- If a weighted sum vanishes after replacing 1 by nearby values, the
net residue mass is at most the allowed defect times the total mass. -/
theorem netMassLeOfVanishingMoment (σ : ι → ℤ) (value : ι → ℂ) {cap : ℝ}
    (small : ∀ i, ‖value i - 1‖ ≤ cap)
    (moment : ∑ i, (σ i : ℂ) * value i = 0) :
    netResidueMass σ ≤ cap * totalResidueMass σ := by
  have netNorm : ‖∑ i, (σ i : ℂ)‖ = netResidueMass σ := by
    rw [← Int.cast_sum, norm_intCast_eq_natAbs, netResidueMass]
  have cancellation : (∑ i, (σ i : ℂ) * (value i - 1)) = -(∑ i, (σ i : ℂ)) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, moment, zero_sub]
  calc
    netResidueMass σ = ‖∑ i, (σ i : ℂ) * (value i - 1)‖ := by
      rw [cancellation, norm_neg, netNorm]
    _ ≤ ∑ i, ‖(σ i : ℂ) * (value i - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i, cap * ((σ i).natAbs : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Complex.norm_mul, norm_intCast_eq_natAbs, mul_comm cap]
      exact mul_le_mul_of_nonneg_left (small i) (Nat.cast_nonneg _)
    _ = cap * totalResidueMass σ := by simp only [totalResidueMass, Finset.mul_sum]

/-- The normalized zeroth moment of the t = 1 case cannot vanish with the
original total residue mass 4 and net residue mass 2. -/
theorem oneMomentIncompatible (σ : ι → ℤ) (remainder : ι → ℂ)
    (total : totalResidueMass σ = 4) (net : netResidueMass σ = 2)
    (small : ∀ i, ‖remainder i‖ ≤ (47 / 200 : ℝ))
    (moment : ∑ i, (σ i : ℂ) * Complex.exp (-remainder i) = 0) : False := by
  have bound := netMassLeOfVanishingMoment σ (fun i => Complex.exp (-remainder i))
    (fun i => oneMomentDefectMargin (small i)) moment
  rw [net, total] at bound
  norm_num at bound

/-- The two normalized moments of the t = 2 case cannot both vanish, given a
first-harmonic approximant with defect at most 0.166 at the marked points. -/
theorem twoMomentsIncompatibleOfModel (σ : ι → ℤ) (ζ remainder : ι → ℂ) (x y : ℝ)
    (total : totalResidueMass σ = 5) (net : netResidueMass σ = 1)
    (model : ∀ i, ‖(1 + (y : ℂ) * ζ i) * Complex.exp (-((x : ℂ) * ζ i)) - 1‖ ≤ 83 / 500)
    (small : ∀ i, ‖remainder i‖ ≤ (1 / 40 : ℝ))
    (moment0 : ∑ i, (σ i : ℂ) * Complex.exp (-((x : ℂ) * ζ i + remainder i)) = 0)
    (moment1 : ∑ i, (σ i : ℂ) * ζ i * Complex.exp (-((x : ℂ) * ζ i + remainder i)) = 0) :
    False := by
  let value := fun i =>
    (1 + (y : ℂ) * ζ i) * Complex.exp (-((x : ℂ) * ζ i + remainder i))
  have combined : ∑ i, (σ i : ℂ) * value i = 0 := by
    calc
      _ = ∑ i, ((σ i : ℂ) * Complex.exp (-((x : ℂ) * ζ i + remainder i)) +
          (y : ℂ) * ((σ i : ℂ) * ζ i * Complex.exp (-((x : ℂ) * ζ i + remainder i)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [value]
        ring
      _ = 0 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, moment0, moment1, mul_zero, add_zero]
  have defect (i : ι) : ‖value i - 1‖ ≤ 191 / 975 := by
    dsimp [value]
    rw [neg_add, Complex.exp_add, ← mul_assoc]
    exact twoMomentDefectMargin (model i) (small i)
  have bound := netMassLeOfVanishingMoment σ value defect combined
  rw [net, total] at bound
  norm_num at bound

/-- The actual affine trial polynomial makes both normalized t = 2 moment
identities impossible on the ordinary closed unit disk. -/
theorem twoMomentsIncompatible (σ : ι → ℤ) (ζ remainder : ι → ℂ) (x : ℝ)
    (total : totalResidueMass σ = 5) (net : netResidueMass σ = 1)
    (amplitudeNonneg : 0 ≤ x) (amplitudeSmall : x ≤ 27 / 50)
    (inDisk : ∀ i, ‖ζ i‖ ≤ 1) (small : ∀ i, ‖remainder i‖ ≤ (1 / 40 : ℝ))
    (moment0 : ∑ i, (σ i : ℂ) * Complex.exp (-((x : ℂ) * ζ i + remainder i)) = 0)
    (moment1 : ∑ i, (σ i : ℂ) * ζ i * Complex.exp (-((x : ℂ) * ζ i + remainder i)) = 0) :
    False :=
  twoMomentsIncompatibleOfModel σ ζ remainder x (correctionCoefficient x) total net
    (fun i => firstHarmonicApproximation amplitudeNonneg amplitudeSmall (inDisk i)) small moment0 moment1

end FiniteMoments

end
end KiwiLean.R400
