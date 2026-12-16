module

public import KiwiLean.R400.LambdaMarkedLoops
public import KiwiLean.R400.WordCertificate

@[expose] public section

/-!
# Marked monodromy of any word for the actual theta covering

The four projected paths are the positive cusp loops and their
reversals. Their exact lifts concatenate after a deck translation
of the remaining path. The endpoint acts by the same signed integer
matrix product as the production WordCertificate, in the same order.
An arbitrary loop can enter via one based homotopy equality.
-/

namespace KiwiLean.R400.LambdaWordMonodromy

open Set Function unitInterval UpperHalfPlane
open scoped Topology MatrixGroups
open Matrix.SpecialLinearGroup
open ThetaDeck LambdaFiniteSymmetries LambdaCompactReduction ThetaLambdaCovering LambdaMarkedLoops
noncomputable section

def generatorSL (letter : Letter) : SL(2, ℤ) :=
  ⟨letter.generator, by cases letter <;> decide⟩

def wordSL (word : Word) : SL(2, ℤ) := (word.map generatorSL).prod

theorem wordSL_nil : wordSL [] = 1 := rfl
theorem wordSL_cons (l : Letter) (w : Word) : wordSL (l :: w) = generatorSL l * wordSL w := rfl

theorem wordSL_coe (word : Word) : (wordSL word : IntMatrix) = wordMatrix word := by
  induction word with
  | nil => rfl
  | cons l rest ih =>
    change l.generator * (wordSL rest : IntMatrix) = l.generator * wordMatrix rest
    rw [ih]

theorem generatorSL_mul_inverse (l : Letter) :
    generatorSL l * generatorSL l.inverse = 1 :=
  Subtype.ext (generator_mul_inverse l)

theorem generatorSL_smul_continuous (l : Letter) : Continuous (fun τ : ℍ => generatorSL l • τ) := by
  change Continuous (fun τ : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ (generatorSL l)) • τ)
  exact continuous_const_smul _

theorem generatorA_eq (τ : ℍ) : generatorSL .A • τ = moveA τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  rw [show (moveA τ : ℂ) = A τ from rfl, A_apply]
  norm_num [generatorSL, Letter.generator]

theorem generatorB_eq (τ : ℍ) : generatorSL .B • τ = moveB τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  rw [show (moveB τ : ℂ) = B τ from rfl, B_apply τ.im_pos]
  norm_num [generatorSL, Letter.generator]
  congr 1
  ring

theorem lambda_generatorSL (l : Letter) (τ : ℍ) : lambdaMap (generatorSL l • τ) = lambdaMap τ := by
  cases l with
  | A => rw [generatorA_eq, lambda_moveA]
  | B => rw [generatorB_eq, lambda_moveB]
  | Ainv =>
    have eq : generatorSL .A • (generatorSL .Ainv • τ) = τ := by
      have inv : generatorSL .A * generatorSL .Ainv = 1 := generatorSL_mul_inverse .A
      rw [← mul_smul, inv, one_smul]
    have h := lambda_moveA (generatorSL .Ainv • τ)
    rwa [← generatorA_eq, eq, eq_comm] at h
  | Binv =>
    have eq : generatorSL .B • (generatorSL .Binv • τ) = τ := by
      have inv : generatorSL .B * generatorSL .Binv = 1 := generatorSL_mul_inverse .B
      rw [← mul_smul, inv, one_smul]
    have h := lambda_moveB (generatorSL .Binv • τ)
    rwa [← generatorB_eq, eq, eq_comm] at h

theorem lambda_wordSL (w : Word) (τ : ℍ) : lambdaMap (wordSL w • τ) = lambdaMap τ := by
  induction w with
  | nil => rw [wordSL_nil, one_smul]
  | cons l rest ih => rw [wordSL_cons, mul_smul, lambda_generatorSL, ih]

def letterLoop (y : ℝ) (hy : 1 ≤ y) : Letter → Path baseTarget baseTarget
  | .A => loopA y hy
  | .B => loopB y hy
  | .Ainv => (loopA y hy).symm
  | .Binv => (loopB y hy).symm

theorem generatorSL_inverse_cancel (l : Letter) (τ : ℍ) :
    generatorSL l.inverse • (generatorSL l • τ) = τ := by
  rw [← mul_smul]
  have h := generatorSL_mul_inverse l.inverse
  have inv : l.inverse.inverse = l := by cases l <;> rfl
  rw [inv] at h
  rw [h, one_smul]

def positiveLiftA (y : ℝ) (hy : 1 ≤ y) : Path baseTau (generatorSL .A • baseTau) :=
  (liftLoopA y hy).cast rfl (generatorA_eq baseTau)

def positiveLiftB (y : ℝ) (hy : 1 ≤ y) : Path baseTau (generatorSL .B • baseTau) :=
  (liftLoopB y hy).cast rfl (generatorB_eq baseTau)

def inverseLift {l : Letter} (γ : Path baseTau (generatorSL l • baseTau)) :
    Path baseTau (generatorSL l.inverse • baseTau) :=
  (γ.symm.map (generatorSL_smul_continuous l.inverse)).cast
    (generatorSL_inverse_cancel l baseTau).symm rfl

def letterLift (y : ℝ) (hy : 1 ≤ y) (l : Letter) : Path baseTau (generatorSL l • baseTau) :=
  match l with
  | .A => positiveLiftA y hy
  | .B => positiveLiftB y hy
  | .Ainv => inverseLift (l := .A) (positiveLiftA y hy)
  | .Binv => inverseLift (l := .B) (positiveLiftB y hy)

theorem letterLift_projects (y : ℝ) (hy : 1 ≤ y) (l : Letter) (u : I) :
    lambdaMap (letterLift y hy l u) = letterLoop y hy l u := by
  cases l
  · rfl
  · rfl
  · change lambdaMap (generatorSL .Ainv • (positiveLiftA y hy).symm u) = _
    rw [lambda_generatorSL]
    rfl
  · change lambdaMap (generatorSL .Binv • (positiveLiftB y hy).symm u) = _
    rw [lambda_generatorSL]
    rfl

def wordLoop (y : ℝ) (hy : 1 ≤ y) : Word → Path baseTarget baseTarget
  | [] => Path.refl _
  | l :: rest => (letterLoop y hy l).trans (wordLoop y hy rest)

theorem wordSL_endpoint_cons (l : Letter) (w : Word) :
    wordSL (l :: w) • baseTau = generatorSL l • (wordSL w • baseTau) := by
  rw [wordSL_cons, mul_smul]

def wordLift (y : ℝ) (hy : 1 ≤ y) (w : Word) : Path baseTau (wordSL w • baseTau) :=
  match w with
  | [] => (Path.refl baseTau).cast rfl (by rw [wordSL_nil, one_smul])
  | l :: rest => ((letterLift y hy l).trans
      ((wordLift y hy rest).map (generatorSL_smul_continuous l))).cast rfl (wordSL_endpoint_cons l rest)

theorem wordLift_projects (y : ℝ) (hy : 1 ≤ y) (w : Word) (u : I) :
    lambdaMap (wordLift y hy w u) = wordLoop y hy w u := by
  induction w generalizing u with
  | nil => rfl
  | cons l rest ih =>
    simp only [wordLift, wordLoop, Path.cast_coe, Path.trans_apply]
    split_ifs with h
    · exact letterLift_projects y hy l _
    · change lambdaMap (generatorSL l • wordLift y hy rest _) = _
      rw [lambda_generatorSL, ih]

/-- Exact marked word endpoint for a based loop in the punctured plane.
The supplied homotopy is the marking of the input loop, not a
hypothesis on the covering map or on the word's matrix action. -/
theorem lift_endpoint_of_marked_word (y : ℝ) (hy : 1 ≤ y) (w : Word)
    (γ : Path baseTarget baseTarget) (marking : γ.Homotopic (wordLoop y hy w)) :
    lambdaMap_isCoveringMap.liftPath γ baseTau γ.source 1 = wordSL w • baseTau := by
  have compare := lambdaMap_isCoveringMap.liftPath_apply_one_eq_of_homotopicRel marking baseTau
    γ.source (wordLoop y hy w).source
  have exactPath : (wordLift y hy w).toContinuousMap =
      lambdaMap_isCoveringMap.liftPath (wordLoop y hy w) baseTau (wordLoop y hy w).source :=
    (lambdaMap_isCoveringMap.eq_liftPath_iff' _).mpr
      ⟨funext (wordLift_projects y hy w), (wordLift y hy w).source⟩
  exact compare.trans ((congrFun (congrArg DFunLike.coe exactPath) 1).symm.trans
    (wordLift y hy w).target)

end
end KiwiLean.R400.LambdaWordMonodromy
