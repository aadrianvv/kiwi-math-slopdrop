module

public import KiwiLean.R402.RationalKernelSelection
public import KiwiLean.R402.GrassmannianSquareZero

@[expose] public section

/-!
# R402 §1: the actual polynomial matrix of the chart annihilators

The two graph annihilators have coefficients −X_ji on the first
summand and δ_ji on the second. Express multiplication by them
in fixed bases of the selected grade and the whole algebra. This
gives an actual polynomial matrix whose kernel is the common
annihilator on each chart fiber. A nonzero kernel in every fiber
on a principal open therefore produces the true selected family
(with polynomial numerator), and the checked chart transversality
makes its span square-zero.
-/

namespace KiwiLean.R402.ChartKernelSquareZero

open scoped BigOperators Matrix
open Module
open KiwiLean.R401.PencilNecessity
open KiwiLean.R402.GrassmannianSquareZero KiwiLean.R402.RationalKernelSelection
open KiwiLean.R402.PolynomialOpenSpan KiwiLean.R402.SquareZeroSpan

noncomputable section

variable {K A σ ι : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The actual coefficient of a graph-annihilator form in the
presentation with four coordinates. -/
def chartCoefficient (K : Type*) [Field K] (j : Fin 2) (t : Fin 2 ⊕ Fin 2) :
    MvPolynomial Chart K :=
  Sum.elim (fun i => -MvPolynomial.X (j,i)) (fun i => MvPolynomial.C (unitRow j i)) t

@[simp] theorem eval_chartCoefficient (x : Chart → K) (j : Fin 2) (t : Fin 2 ⊕ Fin 2) :
    MvPolynomial.eval x (chartCoefficient K j t) = annihilatorForm x j t := by
  cases t <;> simp [chartCoefficient,annihilatorForm,graphMatrix]

/-- The polynomial matrix for multiplying a grade-s element by
both graph annihilators. The row (j,k) uses the k-th coefficient
of the product with the j-th annihilator. -/
def chartMultiplicationMatrix (U : Submodule K A) (forms : Coordinates K →ₗ[K] A)
    (e : Basis ι K A) (f : Basis σ K U) : Matrix (Fin 2 × ι) σ (MvPolynomial Chart K) :=
  fun jk l => ∑ t : Fin 2 ⊕ Fin 2, chartCoefficient K jk.1 t *
    MvPolynomial.C (e.repr ((f l : A) * forms (Pi.single t 1)) jk.2)

theorem eval_chartMultiplicationMatrix_entry (U : Submodule K A) (forms : Coordinates K →ₗ[K] A)
    (e : Basis ι K A) (f : Basis σ K U) (x : Chart → K) (j : Fin 2) (k : ι) (l : σ) :
    ((chartMultiplicationMatrix U forms e f).map (MvPolynomial.eval x)) (j,k) l =
      e.repr ((f l : A) * forms (annihilatorForm x j)) k := by
  classical
  have formExpand : (∑ t : Fin 2 ⊕ Fin 2, annihilatorForm x j t • Pi.single t 1) =
      annihilatorForm x j := by
    simpa using (Pi.basisFun K (Fin 2 ⊕ Fin 2)).sum_equivFun (annihilatorForm x j)
  have hForms : forms (annihilatorForm x j) =
      ∑ t : Fin 2 ⊕ Fin 2, annihilatorForm x j t • forms (Pi.single t 1) := by
    conv_lhs => rw [← formExpand]
    simp only [map_sum,map_smul]
  rw [hForms, Finset.mul_sum]
  simp only [chartMultiplicationMatrix,Matrix.map_apply,map_sum,map_mul,
    eval_chartCoefficient,MvPolynomial.eval_C,mul_smul_comm,map_smul,
    Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]

variable [Fintype σ]

/-- Specializing the matrix really computes the two multiplication
maps in the chosen bases. -/
theorem eval_chartMultiplicationMatrix_mulVec (U : Submodule K A) (forms : Coordinates K →ₗ[K] A)
    (e : Basis ι K A) (f : Basis σ K U) (x : Chart → K) (c : σ → K) (j : Fin 2) (k : ι) :
    ((chartMultiplicationMatrix U forms e f).map (MvPolynomial.eval x)).mulVec c (j,k) =
      e.repr (((f.equivFun.symm c : U) : A)*forms (annihilatorForm x j)) k := by
  classical
  simp only [Matrix.mulVec,dotProduct,eval_chartMultiplicationMatrix_entry]
  rw [Basis.equivFun_symm_apply]
  simp_rw [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
  simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

variable [Fintype ι]

/-- The inclusion into A of a polynomial numerator in the selected
grade's basis, expressed in a basis of the whole algebra. -/
def liftNumerator (U : Submodule K A) (e : Basis ι K A) (f : Basis σ K U)
    (P : σ → MvPolynomial Chart K) (k : ι) : MvPolynomial Chart K :=
  ∑ l, P l * MvPolynomial.C (e.repr (f l : A) k)

theorem eval_liftNumerator_eq (U : Submodule K A) (e : Basis ι K A) (f : Basis σ K U)
    (P : σ → MvPolynomial Chart K) (x : Chart → K) :
    evaluatedVector e (liftNumerator U e f P) x =
      ((f.equivFun.symm (MvPolynomial.eval x ∘ P) : U) : A) := by
  classical
  change (∑ k, MvPolynomial.eval x (liftNumerator U e f P k) • e k) = _
  rw [← Basis.equivFun_symm_apply]
  apply e.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  ext k
  simp only [liftNumerator,map_sum,map_mul,MvPolynomial.eval_C,Basis.equivFun_symm_apply,
    Submodule.coe_sum,Submodule.coe_smul,Basis.equivFun_apply]
  simp only [map_smul,Function.comp_apply,Finset.sum_apply,Finsupp.smul_apply,smul_eq_mul]

/-- From genuine common-kernel vectors in the fibers of a chart,
construct the selected family and its nonzero square-zero span
on a smaller principal open. -/
theorem exists_squareZero_chart_family [Infinite K] {d s : ℕ} (S : GradedSource K A d)
    (below : s+s < d) (forms : Coordinates K →ₗ[K] A)
    (formsRange : LinearMap.range forms = S.piece 1)
    (e : Basis ι K A) (f : Basis σ K (S.piece s))
    (q : MvPolynomial Chart K) (openNonzero : q≠0)
    (nontrivialFiber : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 →
      ∃ u : S.piece s, u≠0 ∧ ∀ j, u.val * forms (annihilatorForm x j) = 0) :
    ∃ (q' : MvPolynomial Chart K) (P : ι → MvPolynomial Chart K), q'≠0 ∧
      (∀ x : Chart → K, MvPolynomial.eval x q' ≠ 0 →
        MvPolynomial.eval x q ≠ 0 ∧ evaluatedVector e P x ≠ 0 ∧ evaluatedVector e P x ∈ S.piece s ∧
          ∀ j, forms (annihilatorForm x j) ∈ linearKillers S (evaluatedVector e P x)) ∧
      Submodule.span K ((evaluatedVector e P) '' {x | MvPolynomial.eval x q' ≠ 0}) *
        Submodule.span K ((evaluatedVector e P) '' {x | MvPolynomial.eval x q' ≠ 0}) = ⊥ := by
  let A' := chartMultiplicationMatrix (S.piece s) forms e f
  have onOpen (x : Chart → K) (hx : MvPolynomial.eval x q ≠ 0) :
      ¬ Function.Injective (A'.map (MvPolynomial.eval x)).mulVec := by
    intro injective
    obtain ⟨u,nonzero,kills⟩ := nontrivialFiber x hx
    let c := f.equivFun u
    have zero : (A'.map (MvPolynomial.eval x)).mulVec c = 0 := by
      ext ⟨j,k⟩
      rw [eval_chartMultiplicationMatrix_mulVec]
      change e.repr (((f.equivFun.symm (f.equivFun u) : S.piece s) : A) *
        forms (annihilatorForm x j)) k = (0 : Fin 2 × ι → K) (j,k)
      rw [LinearEquiv.symm_apply_apply,kills j,map_zero,Finsupp.zero_apply]
      rfl
    have cZero : c = 0 := injective (zero.trans (Matrix.mulVec_zero _).symm)
    exact nonzero (f.equivFun.injective (cZero.trans (map_zero _).symm))
  obtain ⟨P,q',q'Ne,_,chosen⟩ := exists_polynomial_kernel_selection A' q openNonzero onOpen
  let P' := liftNumerator (S.piece s) e f P
  have properties (x : Chart → K) (hx : MvPolynomial.eval x q' ≠ 0) :
      MvPolynomial.eval x q ≠ 0 ∧ evaluatedVector e P' x ≠ 0 ∧ evaluatedVector e P' x ∈ S.piece s ∧
        ∀ j, forms (annihilatorForm x j) ∈ linearKillers S (evaluatedVector e P' x) := by
    obtain ⟨inOld,nonzero,killed⟩ := chosen x hx
    let u := f.equivFun.symm (MvPolynomial.eval x ∘ P)
    have eq : evaluatedVector e P' x = (u:A) := eval_liftNumerator_eq _ _ _ _ _
    refine ⟨inOld,?_,eq.symm ▸ u.property,?_⟩
    · intro zero
      have uzero : u = 0 := Subtype.ext (eq.symm.trans zero)
      apply nonzero
      simpa only [u,LinearEquiv.apply_symm_apply,map_zero] using congrArg f.equivFun uzero
    · intro j
      have formGrade : forms (annihilatorForm x j) ∈ S.piece 1 := by
        rw [← formsRange]
        exact ⟨_,rfl⟩
      refine ⟨formGrade,LinearMap.mem_ker.mpr ?_⟩
      rw [eq]
      change u.val * forms (annihilatorForm x j) = 0
      apply e.repr.injective
      ext k
      have coord := congrFun killed (j,k)
      rw [eval_chartMultiplicationMatrix_mulVec] at coord
      rw [map_zero,Finsupp.zero_apply]
      exact coord
  refine ⟨q',P',q'Ne,properties,?_⟩
  exact span_squareZero_of_chart_selection S below forms formsRange e P' q' q'Ne
    (evaluatedVector e P') (fun _=>1) (fun _ _=> (one_smul K _).symm)
    (fun _ _=>one_ne_zero) (fun x hx=>(properties x hx).2.2.1)
    (fun x hx=>(properties x hx).2.2.2)

end

end KiwiLean.R402.ChartKernelSquareZero
