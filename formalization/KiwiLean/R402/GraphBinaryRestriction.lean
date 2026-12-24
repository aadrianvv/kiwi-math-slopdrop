module

public import KiwiLean.R402.ApolarChartFamily
public import KiwiLean.R402.SquareZeroHilbertBudget

@[expose] public section

/-!
# Restriction to the graph plane gives a nonzero binary inverse form

The two equations W_j − Σ_i a_ji U_i generate the coordinate relations
for the graph plane. In their actual polynomial quotient, substitution
by the graph and inclusion back from the two binary variables agree
with the original polynomial. Consequently a selected complementary
grade element killed by the two equations defines a functional that
factors through restriction to the graph, and remains nonzero by
the actual perfect trace.
-/

namespace KiwiLean.R402.GraphBinaryRestriction

open scoped BigOperators
open Module MvPolynomial
open R401.ApolarTrace R401.ApolarAlgebra R401.PencilCost R401.PencilNecessity
open R402.ApolarChartFamily R402.ApolarDoubleCutKernel R402.GrassmannianSquareZero
open R402.SquareZeroHilbertBudget R402.PolynomialOpenSpan R402.SquareZeroSpan

noncomputable section

variable {K : Type*} [Field K]

/-- The polynomial on the graph obtained by substituting W = A U. -/
def graphVariable (x : Chart → K) : Vars → MvPolynomial (Fin 2) K :=
  Sum.elim (fun i => X i) (fun j => ∑ i, C (graphMatrix x j i) * X i)

def restrictToGraph (x : Chart → K) : MvPolynomial Vars K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval (graphVariable x)

def includeBinary : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial Vars K :=
  MvPolynomial.rename Sum.inl

theorem graphVariable_linear (x : Chart → K) (t : Vars) : (graphVariable x t).IsHomogeneous 1 := by
  cases t with
  | inl i => exact isHomogeneous_X K i
  | inr j =>
    rw [← MvPolynomial.mem_homogeneousSubmodule]
    change (∑ i : Fin 2, C (graphMatrix x j i) * X i) ∈ homogeneousSubmodule (Fin 2) K 1
    apply Submodule.sum_mem (homogeneousSubmodule (Fin 2) K 1)
    intro i _
    exact (MvPolynomial.isHomogeneous_C (Fin 2) (graphMatrix x j i)).mul (isHomogeneous_X K i)

/-- Restriction preserves the literal homogeneous degree. -/
def restrictDegree (x : Chart → K) (r : ℕ) : H Vars K r →ₗ[K] H (Fin 2) K r :=
  ((restrictToGraph x).toLinearMap.domRestrict (H Vars K r)).codRestrict (H (Fin 2) K r)
    (fun p => by
      change restrictToGraph x p ∈ homogeneousSubmodule (Fin 2) K r
      rw [MvPolynomial.mem_homogeneousSubmodule]
      simpa only [one_mul,restrictToGraph] using
        (MvPolynomial.IsHomogeneous.aeval p.property (graphVariable x) (graphVariable_linear x)))

/-- The section from the binary variables also preserves degree. -/
def includeDegree (r : ℕ) : H (Fin 2) K r →ₗ[K] H Vars K r :=
  ((includeBinary (K:=K)).toLinearMap.domRestrict (H (Fin 2) K r)).codRestrict (H Vars K r)
    (fun p => p.property.rename_isHomogeneous)

theorem restrict_include_eq_id (x : Chart → K) :
    (restrictToGraph x).comp includeBinary = AlgHom.id K (MvPolynomial (Fin 2) K) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply,includeBinary,MvPolynomial.rename_X,restrictToGraph,MvPolynomial.aeval_X,graphVariable,Sum.elim_inl,AlgHom.id_apply]

/-- The abstract coefficient vector really is W_j − Σ_i a_ji U_i. -/
theorem chartCutForm_relation (x : Chart → K) (j : Fin 2) :
    (chartCutForm x j : MvPolynomial Vars K) =
      X (Sum.inr j) - includeBinary (graphVariable x (Sum.inr j)) := by
  classical
  let c := annihilatorForm x j
  have expansion : (∑ t : Vars, c t • Pi.basisFun K Vars t) = c :=
    (Pi.basisFun K Vars).sum_equivFun c
  have coordinates :
      (coordinateLinear K c : MvPolynomial Vars K) = ∑ t : Vars, C (c t) * X t := by
    conv_lhs => rw [← expansion]
    rw [map_sum]
    simp only [map_smul,coordinateLinear,Basis.constr_basis,Submodule.coe_sum,Submodule.coe_smul]
    simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  change (coordinateLinear K c : MvPolynomial Vars K) = _
  rw [coordinates,Fintype.sum_sum_type]
  have rightSum : (∑ i : Fin 2, C (c (Sum.inr i)) * (X (Sum.inr i) : MvPolynomial Vars K)) =
      X (Sum.inr j) := by
    rw [Finset.sum_eq_single j]
    · simp only [c,annihilatorForm,Sum.elim_inr,unitRow,Pi.single_eq_same,map_one,one_mul]
    · intro i _ ne
      simp only [c,annihilatorForm,Sum.elim_inr,unitRow,Pi.single_eq_of_ne ne,map_zero,zero_mul]
    · simp
  rw [rightSum]
  simp only [c,annihilatorForm,Sum.elim_inl,map_neg,neg_mul,Finset.sum_neg_distrib,
    graphVariable,Sum.elim_inr,map_sum,map_mul,includeBinary,MvPolynomial.rename_C,MvPolynomial.rename_X]
  exact neg_add_eq_sub _ _

/-- In the coordinate ring of the graph plane, these are the only
relations needed to replace a polynomial by its binary restriction. -/
def graphIdeal (x : Chart → K) : Ideal (MvPolynomial Vars K) :=
  Ideal.span (Set.range (fun j : Fin 2 => (chartCutForm x j : MvPolynomial Vars K)))

theorem graph_diff_mem (x : Chart → K) (p : MvPolynomial Vars K) :
    p - includeBinary (restrictToGraph x p) ∈ graphIdeal x := by
  let Q := Ideal.Quotient.mkₐ K (graphIdeal x)
  have compare : Q = Q.comp (includeBinary.comp (restrictToGraph x)) := by
    apply MvPolynomial.algHom_ext
    intro t
    cases t with
    | inl i =>
      simp only [AlgHom.comp_apply,restrictToGraph,MvPolynomial.aeval_X,
        graphVariable,Sum.elim_inl,includeBinary,MvPolynomial.rename_X]
    | inr j =>
      have relation : (chartCutForm x j : MvPolynomial Vars K) ∈ graphIdeal x :=
        Ideal.subset_span ⟨j,rfl⟩
      have zero := (Ideal.Quotient.eq_zero_iff_mem).mpr relation
      change Q (chartCutForm x j) = 0 at zero
      rw [chartCutForm_relation,map_sub,sub_eq_zero] at zero
      simpa only [AlgHom.comp_apply,restrictToGraph,MvPolynomial.aeval_X] using zero
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  change Q (p - includeBinary (restrictToGraph x p)) = 0
  rw [map_sub,sub_eq_zero]
  exact DFunLike.congr_fun compare p

variable {d : ℕ}

private theorem graphIdeal_le_kill (top : H Vars K d →ₗ[K] K) (x : Chart → K)
    (u : AlgebraOf top) (kills : ∀ j, u * chartForms top (annihilatorForm x j) = 0) :
    graphIdeal x ≤ spanAnnihilator top (Submodule.span K ({u} : Set (AlgebraOf top))) := by
  apply Ideal.span_le.mpr
  rintro p ⟨j,rfl⟩
  apply (mem_spanAnnihilator top _ _).mpr
  intro v hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  change (chartForms top (annihilatorForm x j)) * (c • u) = 0
  rw [mul_smul_comm,mul_comm (chartForms top (annihilatorForm x j)) u,kills j,smul_zero]

/-- Complementary trace represented by u in the ambient polynomial variables. -/
def ambientInverseForm (top : H Vars K d →ₗ[K] K) (s : ℕ) (u : AlgebraOf top) :
    H Vars K (d-s) →ₗ[K] K :=
  ((trace top).comp ((LinearMap.mulLeft K u).comp (quotientMap top).toLinearMap)).domRestrict
    (H Vars K (d-s))

def binaryInverseForm (top : H Vars K d →ₗ[K] K) (s : ℕ) (u : AlgebraOf top) :
    H (Fin 2) K (d-s) →ₗ[K] K :=
  (ambientInverseForm top s u).comp (includeDegree (d-s))

/-- The two cut equations force all ambient tests to factor through
ordinary two-variable graph substitution. -/
theorem inverse_form_factors (top : H Vars K d →ₗ[K] K) {s : ℕ} (x : Chart → K)
    (u : AlgebraOf top) (kills : ∀ j, u * chartForms top (annihilatorForm x j) = 0) :
    ambientInverseForm top s u = (binaryInverseForm top s u).comp (restrictDegree x (d-s)) := by
  ext p
  have diff := graphIdeal_le_kill top x u kills (graph_diff_mem x p)
  have vanishes := (mem_spanAnnihilator top _ _).mp diff u (Submodule.subset_span (by simp))
  rw [map_sub,sub_mul,sub_eq_zero] at vanishes
  change trace top (u * quotientMap top p) =
    trace top (u * quotientMap top (includeBinary (restrictToGraph x p)))
  simpa only [mul_comm] using congrArg (trace top) vanishes

theorem ambientInverseForm_nonzero (top : H Vars K d →ₗ[K] K) {s : ℕ}
    (u : grade top s) (nonzero : u ≠ 0) : ambientInverseForm top s u.val ≠ 0 := by
  intro zero
  apply nonzero
  apply Subtype.ext
  change u.val = 0
  apply pairing_perfect top s u.property (Submodule.zero_mem _)
  rw [map_zero]
  ext z
  obtain ⟨p,hp⟩ := gradeOfRepresentative_surjective top (d-s) z
  have killed := DFunLike.congr_fun zero p
  change trace top (u.val * quotientMap top p) = 0 at killed
  rw [← hp]
  exact killed

/-- In particular the chosen graph plane carries a genuinely nonzero
binary form, not just an ambient functional with unspecified support. -/
theorem binaryInverseForm_nonzero (top : H Vars K d →ₗ[K] K) {s : ℕ} (x : Chart → K)
    (u : grade top s) (nonzero : u ≠ 0)
    (kills : ∀ j, u.val * chartForms top (annihilatorForm x j) = 0) :
    binaryInverseForm top s u.val ≠ 0 := by
  intro zero
  apply ambientInverseForm_nonzero top u nonzero
  rw [inverse_form_factors top x u.val kills,zero,LinearMap.zero_comp]

end

end KiwiLean.R402.GraphBinaryRestriction
