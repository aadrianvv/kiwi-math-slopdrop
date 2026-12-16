module

public import KiwiLean.R400.ThetaLambdaCovering
public import KiwiLean.R400.ThetaDeck
public import KiwiLean.R400.LambdaCuspNome

@[expose] public section

/-!
# Positive prototype monodromy for the actual theta covering

At the common basepoint τ=i the theta ratio equals 1/2. Take a stem
straight up the imaginary axis, move two units to the right on the
cusp horocycle, and return down the translate of the stem. Its
projected loop lifts to A(i), not A⁻¹(i). Reflection of the target
through z ↦ 1−z is realized by S on the source; the reflected loop
therefore lifts to B(i). The q-coordinate turns once positively.
-/

namespace KiwiLean.R400.LambdaMarkedLoops

open Set Function unitInterval UpperHalfPlane
open scoped Topology
open JacobiProduct IntervalReplay ThetaLambdaLaw ThetaLambdaTransforms ThetaDeck
open LambdaFiniteSymmetries LambdaCompactReduction ThetaLambdaCovering
noncomputable section

def baseTau : ℍ := ⟨Complex.I, by simp⟩
def baseTarget : PuncturedPlane := lambdaMap baseTau

theorem S_I : S Complex.I = Complex.I := by simp [S, neg_div]

theorem thetaLambda_I : thetaLambda Complex.I = 1 / 2 := by
  have inside : Complex.I ∈ upper := by change 0 < Complex.I.im; simp
  have h := thetaLambda_S inside
  rw [S_I] at h
  linear_combination (1 / 2 : ℂ) * h

def moveA (τ : ℍ) : ℍ := ⟨A τ, A_upper τ.im_pos⟩
def moveS (τ : ℍ) : ℍ := ⟨S τ, S_upper τ.im_pos⟩
def moveB (τ : ℍ) : ℍ := ⟨B τ, B_upper τ.im_pos⟩

theorem moveA_continuous : Continuous moveA := by
  apply Continuous.upperHalfPlaneMk
  simp_rw [A_apply]
  fun_prop

theorem moveS_continuous : Continuous moveS := by
  apply Continuous.upperHalfPlaneMk
  exact continuous_const.div UpperHalfPlane.continuous_coe (fun z => z.ne_zero)

theorem moveS_base : moveS baseTau = baseTau := UpperHalfPlane.ext S_I

theorem moveS_moveA_base : moveS (moveA baseTau) = moveB baseTau := by
  apply UpperHalfPlane.ext
  change S (A Complex.I) = S (A (S Complex.I))
  rw [S_I]

theorem lambda_moveA (τ : ℍ) : lambdaMap (moveA τ) = lambdaMap τ :=
  Subtype.ext (lambda_A τ.im_pos)

theorem lambda_moveB (τ : ℍ) : lambdaMap (moveB τ) = lambdaMap τ :=
  Subtype.ext (lambda_B τ.im_pos)

theorem reflectTarget_avoids (z : PuncturedPlane) :
    1 - (z : ℂ) ≠ 0 ∧ 1 - (z : ℂ) ≠ 1 := by
  refine ⟨sub_ne_zero.mpr (Ne.symm z.2.2), fun eq => z.2.1 ?_⟩
  linear_combination -eq

def reflectTarget (z : PuncturedPlane) : PuncturedPlane := ⟨1 - (z : ℂ), reflectTarget_avoids z⟩

theorem reflectTarget_continuous : Continuous reflectTarget :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

theorem lambda_moveS (τ : ℍ) : lambdaMap (moveS τ) = reflectTarget (lambdaMap τ) :=
  Subtype.ext (thetaLambda_S τ.im_pos)

theorem reflectTarget_base : reflectTarget baseTarget = baseTarget := by
  change reflectTarget (lambdaMap baseTau) = lambdaMap baseTau
  rw [← lambda_moveS, moveS_base]

def heightPoint (y : ℝ) (h : 0 < y) : ℍ :=
  ⟨Complex.I * (y : ℂ), by simpa [Complex.mul_im] using h⟩

theorem stem_im_pos {y : ℝ} (h : 1 ≤ y) (u : I) :
    0 < (Complex.I * ((1 + (y - 1) * (u : ℝ) : ℝ) : ℂ)).im := by
  have hn : 0 ≤ (y - 1) * (u : ℝ) := mul_nonneg (sub_nonneg.mpr h) u.2.1
  simp [Complex.mul_im]
  linarith

def cuspStem (y : ℝ) (h : 1 ≤ y) : Path baseTau (heightPoint y (zero_lt_one.trans_le h)) where
  toFun u := ⟨Complex.I * ((1 + (y - 1) * (u : ℝ) : ℝ) : ℂ), stem_im_pos h u⟩
  continuous_toFun := by apply Continuous.upperHalfPlaneMk; fun_prop
  source' := by apply UpperHalfPlane.ext; simp [baseTau]
  target' := by apply UpperHalfPlane.ext; simp [heightPoint]

theorem horizontal_im_pos {y : ℝ} (h : 0 < y) (u : I) :
    0 < ((2 * (u : ℝ) : ℝ) + Complex.I * (y : ℂ)).im := by
  simpa [Complex.add_im, Complex.mul_im] using h

def cuspHorizontal (y : ℝ) (h : 0 < y) : Path (heightPoint y h) (moveA (heightPoint y h)) where
  toFun u := ⟨(2 * (u : ℝ) : ℝ) + Complex.I * (y : ℂ), horizontal_im_pos h u⟩
  continuous_toFun := by apply Continuous.upperHalfPlaneMk; fun_prop
  source' := by apply UpperHalfPlane.ext; simp [heightPoint]
  target' := by apply UpperHalfPlane.ext; simp [moveA, heightPoint, A_apply, add_comm]

def liftLoopA (y : ℝ) (h : 1 ≤ y) : Path baseTau (moveA baseTau) :=
  (cuspStem y h).trans ((cuspHorizontal y (zero_lt_one.trans_le h)).trans
    ((cuspStem y h).symm.map moveA_continuous))

def loopA (y : ℝ) (h : 1 ≤ y) : Path baseTarget baseTarget :=
  ((liftLoopA y h).map lambdaMap_isCoveringMap.continuous).cast rfl (lambda_moveA baseTau).symm

def liftLoopB (y : ℝ) (h : 1 ≤ y) : Path baseTau (moveB baseTau) :=
  ((liftLoopA y h).map moveS_continuous).cast moveS_base.symm moveS_moveA_base.symm

def loopB (y : ℝ) (h : 1 ≤ y) : Path baseTarget baseTarget :=
  ((liftLoopB y h).map lambdaMap_isCoveringMap.continuous).cast rfl (lambda_moveB baseTau).symm

theorem loopA_lift_endpoint (y : ℝ) (h : 1 ≤ y) :
    lambdaMap_isCoveringMap.liftPath (loopA y h) baseTau (loopA y h).source 1 = moveA baseTau := by
  have eq : (liftLoopA y h).toContinuousMap =
      lambdaMap_isCoveringMap.liftPath (loopA y h) baseTau (loopA y h).source :=
    (lambdaMap_isCoveringMap.eq_liftPath_iff' _).mpr ⟨rfl, (liftLoopA y h).source⟩
  exact (congrFun (congrArg DFunLike.coe eq) 1).symm.trans (liftLoopA y h).target

theorem loopB_lift_endpoint (y : ℝ) (h : 1 ≤ y) :
    lambdaMap_isCoveringMap.liftPath (loopB y h) baseTau (loopB y h).source 1 = moveB baseTau := by
  have eq : (liftLoopB y h).toContinuousMap =
      lambdaMap_isCoveringMap.liftPath (loopB y h) baseTau (loopB y h).source :=
    (lambdaMap_isCoveringMap.eq_liftPath_iff' _).mpr ⟨rfl, (liftLoopB y h).source⟩
  exact (congrFun (congrArg DFunLike.coe eq) 1).symm.trans (liftLoopB y h).target

theorem loopB_reflect (y : ℝ) (h : 1 ≤ y) :
    loopB y h = ((loopA y h).map reflectTarget_continuous).cast
      reflectTarget_base.symm reflectTarget_base.symm := by
  ext u
  exact congrArg Subtype.val (lambda_moveS (liftLoopA y h u))

def positiveTurn (u : I) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * ((u : ℝ) : ℂ))

theorem positiveTurn_continuous : Continuous positiveTurn := by unfold positiveTurn; fun_prop
theorem positiveTurn_zero : positiveTurn 0 = 1 := by simp [positiveTurn]
theorem positiveTurn_one : positiveTurn 1 = 1 := by simp [positiveTurn, Complex.exp_two_pi_mul_I]
theorem positiveTurn_norm (u : I) : ‖positiveTurn u‖ = 1 := by
  rw [positiveTurn, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem nome_cuspHorizontal (y : ℝ) (h : 0 < y) (u : I) :
    exactNome (cuspHorizontal y h u) = exactNome (heightPoint y h) * positiveTurn u := by
  have hc : (cuspHorizontal y h u : ℂ) =
      2 * ((u : ℝ) : ℂ) + Complex.I * (y : ℂ) := by
    change ((2 * (u : ℝ) : ℝ) : ℂ) + Complex.I * ↑y = _
    push_cast
    rfl
  rw [hc, exactNome, exactNome, positiveTurn, ← Complex.exp_add]
  congr 1
  change Complex.I * ↑Real.pi * (2 * ↑(u : ℝ) + Complex.I * ↑y) =
    Complex.I * ↑Real.pi * (Complex.I * ↑y) + 2 * ↑Real.pi * Complex.I * ↑(u : ℝ)
  ring

end
end KiwiLean.R400.LambdaMarkedLoops
