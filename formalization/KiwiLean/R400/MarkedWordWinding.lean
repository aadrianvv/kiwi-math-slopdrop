import KiwiLean.R400.LoopLogIncrement
import KiwiLean.R400.LambdaCuspInjectivity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# R400: the actual A/B marked loops have the two claimed windings

At sufficiently large height, the exact theta λ ratio on the
horizontal cusp arc is 16 times the positive-turn nome times
a fourth power of a ratio of theta cores. The cores are near
one and have closing principal logarithms. The complementary
value 1 − λ is also in the right half-plane. Transport these
counts through the actual cusp stem and reflect for B, then
use the true additive log-increment calculus on marked words.
-/

set_option autoImplicit false

namespace KiwiLean.R400.MarkedWordWinding

open Set Function unitInterval UpperHalfPlane
open LambdaMarkedLoops LambdaCompactReduction LambdaFiniteSymmetries ThetaLambdaCovering
open LambdaCuspInjectivity LambdaWordMonodromy
open LoopLogIncrement JacobiProduct StripAmplitude ThetaCusp SampleD IntervalReplay
noncomputable section

/-- Winding around the ordered punctures 0 and 1. The second projection
is 1 − z so the reflection interchanges the two without a sign change. -/
abbrev PuncturedLogCounts {x z : PuncturedPlane} (p : Path x z) (m n : ℤ) :=
  HasLogIncrement (fun u => (p u : ℂ)) m ∧ HasLogIncrement (fun u => 1 - (p u : ℂ)) n

theorem puncturedLogCounts_trans {x y z : PuncturedPlane} {p : Path x y} {q : Path y z}
    {m₀ m₁ n₀ n₁ : ℤ} (first : PuncturedLogCounts p m₀ m₁)
    (second : PuncturedLogCounts q n₀ n₁) :
    PuncturedLogCounts (p.trans q) (m₀ + n₀) (m₁ + n₁) := by
  constructor
  · change HasLogIncrement (fun u => (((p.trans q).map aroundZero.continuous) u : ℂ)) (m₀ + n₀)
    rw [Path.map_trans]
    exact logIncrement_path_trans first.1 second.1
  · change HasLogIncrement (fun u => (((p.trans q).map aroundOne.continuous) u : ℂ)) (m₁ + n₁)
    rw [Path.map_trans]
    exact logIncrement_path_trans first.2 second.2

theorem puncturedLogCounts_symm {x z : PuncturedPlane} {p : Path x z} {m n : ℤ}
    (counts : PuncturedLogCounts p m n) : PuncturedLogCounts p.symm (-m) (-n) := by
  constructor
  · change HasLogIncrement (fun u => ((p.symm.map aroundZero.continuous) u : ℂ)) (-m)
    rw [← Path.map_symm]
    exact logIncrement_path_symm counts.1
  · change HasLogIncrement (fun u => ((p.symm.map aroundOne.continuous) u : ℂ)) (-n)
    rw [← Path.map_symm]
    exact logIncrement_path_symm counts.2

theorem puncturedLogCounts_of_free_homotopy {x z : PuncturedPlane} {p : Path x x} {q : Path z z}
    (H : ClosedLoopHomotopy p q) {m n : ℤ} (counts : PuncturedLogCounts p m n) :
    PuncturedLogCounts q m n :=
  ⟨logIncrement_of_closed_homotopy (map_closed_loop_homotopy H aroundZero) counts.1,
   logIncrement_of_closed_homotopy (map_closed_loop_homotopy H aroundOne) counts.2⟩

/-- A closed curve through the right half-plane has its actual
principal log as a closing lift. -/
theorem logIncrement_zero_of_re_pos (curve : C(I, ℂ)) (closed : curve 1 = curve 0)
    (rePositive : ∀ u, 0 < (curve u).re) : HasLogIncrement curve 0 := by
  have slit (u : I) : curve u ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (rePositive u))
  have cont : Continuous (fun u => Complex.log (curve u)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (analyticAt_clog (slit u)).continuousAt.comp curve.continuous.continuousAt
  refine ⟨⟨_, cont⟩, fun u => Complex.exp_log ?_, ?_⟩
  · intro zero
    simpa [zero] using rePositive u
  · change Complex.log (curve 1) = Complex.log (curve 0) + turn 0
    rw [closed, turn_zero, add_zero]

private theorem horizontal_height (y : ℝ) (h : 0 < y) (u : I) :
    (cuspHorizontal y h u).im = y := by
  change ((((2 * (u : ℝ) : ℝ) : ℂ)) + Complex.I * (y : ℂ)).im = y
  simp [Complex.add_im, Complex.mul_im]

/-- The actual horizontal cusp path projects to a closed λ loop. -/
def cuspImageLoop (y : ℝ) (h : 0 < y) :
    Path (lambdaMap (heightPoint y h)) (lambdaMap (heightPoint y h)) :=
  ((cuspHorizontal y h).map lambdaMap_isLocalHomeomorph.continuous).cast
    rfl (lambda_moveA (heightPoint y h)).symm

private def cuspStemImage (y : ℝ) (hy : 1 ≤ y) :
    Path baseTarget (lambdaMap (heightPoint y (zero_lt_one.trans_le hy))) :=
  (cuspStem y hy).map lambdaMap_isLocalHomeomorph.continuous

private theorem loopA_is_conjugate_cusp (y : ℝ) (hy : 1 ≤ y) :
    loopA y hy = (cuspStemImage y hy).trans
      ((cuspImageLoop y (zero_lt_one.trans_le hy)).trans (cuspStemImage y hy).symm) := by
  apply DFunLike.ext
  intro u
  change lambdaMap (((cuspStem y hy).trans ((cuspHorizontal y (zero_lt_one.trans_le hy)).trans
    ((cuspStem y hy).symm.map moveA_continuous))) u) = _
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · rfl
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rfl
    · exact lambda_moveA _

/-- The projected A stem is only a choice of basing, removable by a
genuine free homotopy of the actual same cusp loop. -/
def cuspImageLoop_free_loopA (y : ℝ) (hy : 1 ≤ y) :
    ClosedLoopHomotopy (cuspImageLoop y (zero_lt_one.trans_le hy)) (loopA y hy) := by
  rw [loopA_is_conjugate_cusp]
  let p := cuspStemImage y hy
  let q := cuspImageLoop y (zero_lt_one.trans_le hy)
  have before : (p.trans (q.trans p.symm)).Homotopic ((p.trans q).trans p.symm) :=
    (Path.Homotopic.trans_assoc _ _ _).symm
  have after : (p.symm.trans (p.trans q)).Homotopic q :=
    (Path.Homotopic.trans_assoc _ _ _).symm.trans
      (((Path.Homotopic.symm_trans p).hcomp (Path.Homotopic.refl q)).trans
        (Path.Homotopic.refl_trans q))
  exact ((Path.Homotopy.toClosedLoopHomotopy before.some).trans
    ((closedLoopTransSwap (p.trans q) p.symm).trans
      (Path.Homotopy.toClosedLoopHomotopy after.some))).symm

private theorem horizontal_core_closes (t : ℕ) (y : ℝ) (h : 0 < y)
    (small : ∀ u, ‖exactNome (cuspHorizontal y h u : ℂ)‖ < 1 / 10) :
    HasLogIncrement (fun u => powerSeries (thetaCoefficient t) (exactNome (cuspHorizontal y h u : ℂ))) 0 := by
  let core := fun u : I => powerSeries (thetaCoefficient t) (exactNome (cuspHorizontal y h u : ℂ))
  have cont : Continuous core := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have pathCont : Continuous (fun u : I => (cuspHorizontal y h u : ℂ)) :=
      UpperHalfPlane.continuous_coe.comp (cuspHorizontal y h).continuous
    exact ContinuousAt.comp (f := fun u : I => (cuspHorizontal y h u : ℂ))
      (g := fun z : ℂ => powerSeries (thetaCoefficient t) (exactNome z)) (x := u)
      (thetaSeriesCore_hasDerivAt t (cuspHorizontal y h u).im_pos).continuousAt pathCont.continuousAt
  have closed : core 1 = core 0 := by
    dsimp only [core]
    rw [nome_cuspHorizontal, nome_cuspHorizontal, positiveTurn_one, positiveTurn_zero]
  have rePositive (u : I) : 0 < (core u).re := by
    have bound := norm_core_sub_one_le t ((small u).trans (by norm_num : (1 : ℝ) / 10 < 1))
    have denom : 0 < 1 - ‖exactNome (cuspHorizontal y h u : ℂ)‖ := by linarith [small u]
    have smallCore : ‖core u - 1‖ < 1 := bound.trans_lt
      ((div_lt_iff₀ denom).mpr (by linarith [small u]))
    have left := (abs_le.mp (Complex.abs_re_le_norm (core u - 1))).1
    rw [Complex.sub_re, Complex.one_re] at left
    linarith
  exact logIncrement_zero_of_re_pos ⟨core, cont⟩ closed rePositive

/-- Choose a sufficiently high concrete cusp and prove the winding
pair of the literal marked A path. -/
theorem exists_marked_A_zero_one_turns :
    ∃ y : ℝ, ∃ hy : 1 ≤ y, PuncturedLogCounts (loopA y hy) 1 0 := by
  obtain ⟨Yq, qSmall⟩ := eventually_small_nome_at_height (show (0 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨Yvalue, lambdaSmall⟩ := eventually_small_at_height (show (0 : ℝ) < 1 / 2 by norm_num)
  let y := max 1 (max Yq Yvalue)
  have hy : 1 ≤ y := le_max_left _ _
  let h : 0 < y := zero_lt_one.trans_le hy
  let H := cuspImageLoop y h
  have qBound (u : I) : ‖exactNome (cuspHorizontal y h u : ℂ)‖ < 1 / 10 :=
    qSmall (cuspHorizontal y h u)
      (by rw [horizontal_height]; exact (le_max_left _ _).trans (le_max_right _ _))
  have valueBound (u : I) : ‖(H u : ℂ)‖ < 1 / 2 :=
    lambdaSmall (cuspHorizontal y h u)
      (by rw [horizontal_height]; exact (le_max_right _ _).trans (le_max_right _ _))
  let nome := fun u : I => exactNome (cuspHorizontal y h u : ℂ)
  let cores := fun (t : ℕ) (u : I) => powerSeries (thetaCoefficient t) (nome u)
  have nomeCount : HasLogIncrement nome 1 := by
    have constant := logIncrement_constant (z := exactNome (heightPoint y h))
      (Complex.exp_ne_zero _)
    have product : HasLogIncrement (fun u => exactNome (heightPoint y h) * positiveTurn u) 1 := by
      simpa only [zero_add] using logIncrement_mul constant positiveTurn_logIncrement
    exact hasLogIncrement_congr product (fun u => (nome_cuspHorizontal y h u).symm)
  have denomCount : HasLogIncrement (cores 1) 0 := horizontal_core_closes 1 y h qBound
  have numerCount : HasLogIncrement (cores 2) 0 := horizontal_core_closes 2 y h qBound
  have invDenomCount : HasLogIncrement (fun u => (cores 1 u)⁻¹) 0 := by
    simpa only [zpow_neg_one, mul_zero] using logIncrement_zpow denomCount (-1)
  have ratioCount : HasLogIncrement (fun u => cores 2 u / cores 1 u) 0 := by
    simpa only [div_eq_mul_inv, add_zero] using logIncrement_mul numerCount invDenomCount
  have powCount : HasLogIncrement (fun u => (cores 2 u / cores 1 u) ^ (4 : ℕ)) 0 := by
    simpa only [zpow_natCast, mul_zero] using logIncrement_zpow ratioCount ((4 : ℕ) : ℤ)
  have scaledNome : HasLogIncrement (fun u => 16 * nome u) 1 := by
    simpa only [zero_add] using logIncrement_mul
      (logIncrement_constant (z := 16) (by norm_num)) nomeCount
  have zeroCount : HasLogIncrement (fun u => (H u : ℂ)) 1 := by
    have product : HasLogIncrement (fun u => 16 * nome u * (cores 2 u / cores 1 u) ^ (4 : ℕ)) 1 := by
      simpa only [add_zero] using logIncrement_mul scaledNome powCount
    exact hasLogIncrement_congr product (fun u => (upperLambda_eq_lambdaOfNome (cuspHorizontal y h u)).symm)
  let oneCurve : C(I, ℂ) := ⟨fun u => 1 - (H u : ℂ),
    continuous_const.sub (continuous_subtype_val.comp H.continuous)⟩
  have oneClosed : oneCurve 1 = oneCurve 0 :=
    congrArg (fun z : PuncturedPlane => 1 - (z : ℂ)) (H.target.trans H.source.symm)
  have onePositive (u : I) : 0 < (oneCurve u).re := by
    change 0 < (1 - (H u : ℂ)).re
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (H u : ℂ), valueBound u]
  have oneCount : HasLogIncrement (fun u => 1 - (H u : ℂ)) 0 :=
    logIncrement_zero_of_re_pos oneCurve oneClosed onePositive
  exact ⟨y, hy, puncturedLogCounts_of_free_homotopy (cuspImageLoop_free_loopA y hy) ⟨zeroCount, oneCount⟩⟩

/-- On a good cusp basing, winding around each puncture equals the
actual signed exponent sum of the given literal marked word. -/
theorem wordLoop_exact_logCounts_of_A (y : ℝ) (hy : 1 ≤ y)
    (countsA : PuncturedLogCounts (loopA y hy) 1 0) (word : Word) :
    PuncturedLogCounts (wordLoop y hy word) (exponentA word) (exponentB word) := by
  have countsB : PuncturedLogCounts (loopB y hy) 0 1 := by
    have reflected (u : I) : (loopB y hy u : ℂ) = 1 - (loopA y hy u : ℂ) :=
      congrArg (fun p : Path baseTarget baseTarget => (p u : ℂ)) (loopB_reflect y hy)
    exact ⟨hasLogIncrement_congr countsA.2 (fun u => (reflected u).symm),
      hasLogIncrement_congr countsA.1 (fun u => by rw [reflected]; ring)⟩
  have single (letter : Letter) :
      PuncturedLogCounts (letterLoop y hy letter) (exponentA [letter]) (exponentB [letter]) := by
    cases letter
    · simpa only [letterLoop, show exponentA [.A] = 1 by decide,
        show exponentB [.A] = 0 by decide] using countsA
    · simpa only [letterLoop, show exponentA [.B] = 0 by decide,
        show exponentB [.B] = 1 by decide] using countsB
    · simpa only [letterLoop, show exponentA [.Ainv] = -1 by decide,
        show exponentB [.Ainv] = 0 by decide, neg_zero] using puncturedLogCounts_symm countsA
    · simpa only [letterLoop, show exponentA [.Binv] = 0 by decide,
        show exponentB [.Binv] = -1 by decide, neg_zero] using puncturedLogCounts_symm countsB
  induction word with
  | nil =>
    change HasLogIncrement (fun _ => (baseTarget : ℂ)) 0 ∧ HasLogIncrement (fun _ => 1 - (baseTarget : ℂ)) 0
    exact ⟨logIncrement_constant baseTarget.2.1, logIncrement_constant (sub_ne_zero.mpr baseTarget.2.2.symm)⟩
  | cons letter tail ih =>
    change PuncturedLogCounts ((letterLoop y hy letter).trans (wordLoop y hy tail))
      (exponentA ([letter] ++ tail)) (exponentB ([letter] ++ tail))
    rw [exponentA_append, exponentB_append]
    exact puncturedLogCounts_trans (single letter) ih

/-- A single chosen actual basing works for both punctures and all words. -/
theorem exists_marked_cusp_basing_for_exact_winding :
    ∃ y : ℝ, ∃ hy : 1 ≤ y, ∀ word,
      PuncturedLogCounts (wordLoop y hy word) (exponentA word) (exponentB word) := by
  obtain ⟨y, hy, counts⟩ := exists_marked_A_zero_one_turns
  exact ⟨y, hy, wordLoop_exact_logCounts_of_A y hy counts⟩

end

end KiwiLean.R400.MarkedWordWinding
