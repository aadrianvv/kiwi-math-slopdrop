module

public import KiwiLean.R401.GenericRankOpen
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer

@[expose] public section

/-!
# R402 §1: a genuine rational kernel selection on a principal open

A polynomial matrix whose fibers have nonzero kernel on one nonempty
principal open cannot have an injective generic matrix over the
function field. Otherwise clear the finitely many denominators of
a left inverse and specialize the resulting polynomial identity
B A = c I away from c = 0. This contradicts the fiber condition.
A nonzero generic kernel vector can itself be cleared of
denominators. Its polynomial numerator is nonzero on a smaller
principal open by keeping one nonzero coordinate.
-/

namespace KiwiLean.R402.RationalKernelSelection

open scoped BigOperators Matrix nonZeroDivisors
open Module Matrix KiwiLean.R401.GenericRankOpen

noncomputable section

section FractionField

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]

/-- Clear one nonzero common denominator of a finite tuple, retaining
every coordinate identity. -/
theorem clear_tuple {ι : Type*} [Finite ι] (f : ι → F) :
    ∃ (c : R) (_ : c ≠ 0) (P : ι → R),
      ∀ i, algebraMap R F (P i) = algebraMap R F c * f i := by
  obtain ⟨c,cleared⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) f
  choose P hP using cleared
  exact ⟨c.val,nonZeroDivisors.coe_ne_zero c,P,fun i => by
    simpa only [Algebra.smul_def] using hP i⟩

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A matrix that has a left inverse in the fraction field has a
polynomial/integral left inverse up to a nonzero scalar. -/
theorem clear_left_inverse [DecidableEq n] (A : Matrix m n R) (C : Matrix n m F)
    (inverse : C * A.map (algebraMap R F) = 1) :
    ∃ (c : R) (_ : c≠0) (B : Matrix n m R), B*A = c • (1 : Matrix n n R) := by
  obtain ⟨c,nonzero,P,hP⟩ := clear_tuple (R:=R) (fun ij : n × m => C ij.1 ij.2)
  let B : Matrix n m R := fun i j => P (i,j)
  have mappedB : B.map (algebraMap R F) = algebraMap R F c • C := by
    ext i j
    exact hP (i,j)
  have mappedOne : (c • (1 : Matrix n n R)).map (algebraMap R F) =
      algebraMap R F c • (1 : Matrix n n F) := by
    ext i j
    by_cases eq : i=j <;> simp [eq,smul_eq_mul]
  have matrixEq : (B*A).map (algebraMap R F) = (c • (1 : Matrix n n R)).map (algebraMap R F) := by
    rw [Matrix.map_mul,mappedB,Matrix.smul_mul,inverse,mappedOne]
  refine ⟨c,nonzero,B,?_⟩
  ext i j
  apply IsFractionRing.injective R F
  exact congrArg (fun M : Matrix n n F => M i j) matrixEq

omit [Fintype m] in
/-- A nonzero generic kernel vector can be taken with integral
coordinates; the cleared vector stays nonzero. -/
theorem clear_kernel_vector (A : Matrix m n R) (w : n → F) (nonzero : w≠0)
    (killed : (A.map (algebraMap R F)).mulVec w = 0) :
    ∃ P : n → R, P≠0 ∧ A.mulVec P=0 := by
  obtain ⟨c,cNe,P,hP⟩ := clear_tuple (R:=R) w
  have tupleEq : algebraMap R F ∘ P = algebraMap R F c • w := funext hP
  have mapNe : algebraMap R F c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 cNe
  refine ⟨P,?_,?_⟩
  · intro zero
    rw [zero] at tupleEq
    have zeroTuple : algebraMap R F c • w = 0 := by
      rw [← tupleEq]
      ext i
      simp
    exact nonzero ((smul_eq_zero.mp zeroTuple).resolve_left mapNe)
  · ext i
    apply IsFractionRing.injective R F
    rw [RingHom.map_mulVec,tupleEq,Matrix.mulVec_smul,killed,smul_zero]
    simp

end FractionField

section PolynomialMatrix

variable {K σ m n : Type*} [Field K] [Infinite K] [Fintype m] [Fintype n]

abbrev PolynomialRing (K σ : Type*) [Field K] := MvPolynomial σ K

/-- Injectivity in the function field would hold on a nonempty
principal open after clearing a left inverse, contradicting the
prescribed fiber kernels. -/
theorem generic_not_injective_of_fiber_kernels (A : Matrix m n (MvPolynomial σ K))
    (q : MvPolynomial σ K) (openNonzero : q≠0)
    (nontrivialFiber : ∀ x : σ → K, MvPolynomial.eval x q ≠ 0 →
      ¬ Function.Injective (A.map (MvPolynomial.eval x)).mulVec) :
    ¬ Function.Injective (A.map (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))).mulVec := by
  classical
  intro generic
  let R := MvPolynomial σ K
  let F := FractionRing R
  let A' := A.map (algebraMap R F)
  obtain ⟨f,left⟩ := A'.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr generic)
  let C := LinearMap.toMatrix' f
  have leftMat : C*A'=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,Matrix.toLin'_toMatrix',Matrix.toLin'_apply',left]
  obtain ⟨c,cNe,B,product⟩ := clear_left_inverse A C leftMat
  have openProd : c*q≠0 := mul_ne_zero cNe openNonzero
  have pointExists : ∃ x : σ → K, MvPolynomial.eval x (c*q) ≠ 0 := by
    by_contra! vanishes
    exact openProd (zero_of_all_evaluations (c*q) vanishes)
  obtain ⟨x,xOpen⟩ := pointExists
  rw [map_mul,mul_ne_zero_iff] at xOpen
  have mappedIdentity : (c • (1 : Matrix n n R)).map (MvPolynomial.eval x) =
      MvPolynomial.eval x c • (1 : Matrix n n K) := by
    ext i j
    by_cases eq : i=j <;> simp [eq,smul_eq_mul]
  have evaluatedProduct : B.map (MvPolynomial.eval x) * A.map (MvPolynomial.eval x) =
      MvPolynomial.eval x c • (1 : Matrix n n K) := by
    rw [← Matrix.map_mul,product,mappedIdentity]
  apply nontrivialFiber x xOpen.2
  intro u v equal
  have eq := congrArg (B.map (MvPolynomial.eval x)).mulVec equal
  simp only [Matrix.mulVec_mulVec,evaluatedProduct,Matrix.smul_mulVec,Matrix.one_mulVec] at eq
  exact (smul_right_injective _ xOpen.1) eq

/-- The genuine selected numerator vector; no nonzero-rational-
selection premise. It lies in the kernel identically, and is
nonzero wherever the one indicated coordinate is nonzero. -/
theorem exists_polynomial_kernel_selection (A : Matrix m n (MvPolynomial σ K))
    (q : MvPolynomial σ K) (openNonzero : q≠0)
    (nontrivialFiber : ∀ x : σ → K, MvPolynomial.eval x q ≠ 0 →
      ¬ Function.Injective (A.map (MvPolynomial.eval x)).mulVec) :
    ∃ (P : n → MvPolynomial σ K) (p : MvPolynomial σ K),
      p≠0 ∧ A.mulVec P=0 ∧
      ∀ x : σ → K, MvPolynomial.eval x p ≠ 0 →
        MvPolynomial.eval x q ≠ 0 ∧
        (MvPolynomial.eval x ∘ P) ≠ 0 ∧
        (A.map (MvPolynomial.eval x)).mulVec (MvPolynomial.eval x ∘ P) = 0 := by
  classical
  let A' := A.map (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))
  have noninjective := generic_not_injective_of_fiber_kernels A q openNonzero nontrivialFiber
  have nontriv : A'.mulVecLin.ker ≠ ⊥ := fun zero =>
    noninjective (LinearMap.ker_eq_bot.mp zero)
  obtain ⟨w,inKer,wNe⟩ := (Submodule.ne_bot_iff _).mp nontriv
  obtain ⟨P,PNe,Pker⟩ := clear_kernel_vector A w wNe (LinearMap.mem_ker.mp inKer)
  have coordinate : ∃ j, P j ≠ 0 := by
    by_contra! zero
    exact PNe (funext zero)
  obtain ⟨j,jNe⟩ := coordinate
  refine ⟨P,q * P j,mul_ne_zero openNonzero jNe,Pker,?_⟩
  intro x xOpen
  rw [map_mul,mul_ne_zero_iff] at xOpen
  refine ⟨xOpen.1,?_,?_⟩
  · intro zero
    exact xOpen.2 (congrFun zero j)
  · ext i
    rw [← RingHom.map_mulVec,Pker]
    simp

end PolynomialMatrix

end

end KiwiLean.R402.RationalKernelSelection
