import KiwiLean.R402.GraphBinaryRestriction
import KiwiLean.R402.BinaryApolarProfile
import KiwiLean.R401.ApolarMonomialMatrix

/-!
# The binary apolar order is constant on a smaller principal chart open

For a polynomially selected ambient vector, the binary complementary
trace is polynomial in the chart coordinates. Write its degree-r
catalecticant in the genuine homogeneous monomial bases. Choose a
point of largest first-relation order on the inherited open, and keep
a nonzero minor in the degree just before that relation. This forces
full rank in that degree on the smaller open, so the order cannot
drop there. No root factorization or analytic local labeling is used.
-/

namespace KiwiLean.R402.GenericBinaryOrder

open scoped BigOperators
open Module MvPolynomial Matrix
open R401.ApolarTrace R401.ColexRealizationShadow R401.KernelSection R401.ApolarMonomialMatrix R401.GenericRankOpen R401.PencilNecessity
open R402.ApolarChartFamily R402.GrassmannianSquareZero R402.PolynomialOpenSpan R402.SquareZeroSpan
open R402.GraphBinaryRestriction R402.BinaryApolarProfile
open R401.ApolarAlgebra

noncomputable section

variable {K : Type*} [Field K] {d : ℕ} {ι : Type*} [Fintype ι]

def chartBinaryFamily (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K) (x : Chart → K) :
    H (Fin 2) K (d-s) →ₗ[K] K :=
  binaryInverseForm top s (evaluatedVector e P x)

/-- Polynomial entry data for the actual binary apolar pairing. -/
def catalecticant (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K) {r : ℕ} (within : r ≤ d-s) :
    Matrix (Exponent (Fin 2) (d-s-r)) (Exponent (Fin 2) r) (MvPolynomial Chart K) :=
  fun b a => ∑ j, P j * C (binaryInverseForm top s (e j) (homogeneousBasis (d-s) (exponentSum within a b)))

theorem eval_catalecticant_entry (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    {r : ℕ} (within : r ≤ d-s) (x : Chart → K) (a : Exponent (Fin 2) r) (b : Exponent (Fin 2) (d-s-r)) :
    ((catalecticant top s e P within).map (MvPolynomial.eval x)) b a =
      chartBinaryFamily top s e P x (homogeneousBasis (d-s) (exponentSum within a b)) := by
  classical
  simp only [catalecticant,Matrix.map_apply,map_sum,map_mul,MvPolynomial.eval_C]
  let z : H (Fin 2) K (d-s) := homogeneousBasis (d-s) (exponentSum within a b)
  change (∑ j, MvPolynomial.eval x (P j) * binaryInverseForm top s (e j) z) =
    trace top (evaluatedVector e P x * quotientMap top (includeBinary z))
  rw [evaluatedVector,Finset.sum_mul]
  simp_rw [smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  rfl

theorem eval_catalecticant_rank (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    {r : ℕ} (within : r ≤ d-s) (x : Chart → K) :
    ((catalecticant top s e P within).map (MvPolynomial.eval x)).rank =
      binaryHilbert (chartBinaryFamily top s e P x) r := by
  let F := chartBinaryFamily top s e P x
  let values : Exponent (Fin 2) (d-s) → K := fun a => F (homogeneousBasis (d-s) a)
  have traces : traceFromValues values = F := by
    apply (homogeneousBasis (K:=K) (d-s)).ext
    exact fun a => traceFromValues_on_basis values a
  have matrices :
      (catalecticant top s e P within).map (MvPolynomial.eval x) = traceMatrix within values := by
    ext b a
    exact eval_catalecticant_entry top s e P within x a b
  rw [matrices]
  change (traceMatrix within values).rank = binaryHilbert F r
  rw [← apolar_quotientPiece_eq_traceMatrix_rank within values,traces]
  rfl

/-- Keep the actual first equation degree constant by one nonzero
polynomial minor in the highest full degree. -/
theorem exists_open_constant_binary_order [Infinite K] (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (q : MvPolynomial Chart K) (openNonzero : q ≠ 0)
    (nonzero : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 → chartBinaryFamily top s e P x ≠ 0) :
    ∃ (q' : MvPolynomial Chart K) (b : ℕ), q' ≠ 0 ∧ 0 < b ∧ 2*b≤d-s+2 ∧
      ∀ x : Chart → K, MvPolynomial.eval x q' ≠ 0 →
        MvPolynomial.eval x q ≠ 0 ∧ firstBinaryOrder (chartBinaryFamily top s e P x) = b ∧
        ∀ r≤d-s, binaryHilbert (chartBinaryFamily top s e P x) r =
          min (r+1) (min b (d-s-r+1)) := by
  classical
  let F := chartBinaryFamily top s e P
  let Orders : Set ℕ := {a | ∃ x : Chart → K, MvPolynomial.eval x q ≠ 0 ∧ firstBinaryOrder (F x) = a}
  have openPoint : ∃ x : Chart → K, MvPolynomial.eval x q ≠ 0 := by
    by_contra! none
    exact openNonzero (zero_of_all_evaluations q none)
  obtain ⟨x,hx⟩ := openPoint
  have ordersInhabited : Orders.Nonempty := ⟨firstBinaryOrder (F x),⟨x,hx,rfl⟩⟩
  have ordersBounded : BddAbove Orders := by
    refine ⟨d-s+2,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have cutoff := (binary_first_order_profile (F y) (nonzero y hy)).2.1
    omega
  let b := sSup Orders
  obtain ⟨atMax,maxOnOpen,maxOrder⟩ : b ∈ Orders := Nat.sSup_mem ordersInhabited ordersBounded
  have orderMax (x : Chart → K) (hx : MvPolynomial.eval x q ≠ 0) :
      firstBinaryOrder (F x) ≤ b :=
    le_csSup ordersBounded (show firstBinaryOrder (F x) ∈ Orders from ⟨x,hx,rfl⟩)
  have resultAtMax := binary_first_order_profile (F atMax) (nonzero atMax maxOnOpen)
  have positive : 0 < b := maxOrder ▸ resultAtMax.1
  have cutoff : 2*b≤d-s+2 := maxOrder ▸ resultAtMax.2.1
  let r := b-1
  have inDegree : r ≤ d-s := by dsimp [r]; omega
  have largestFull : binaryHilbert (F atMax) r = r+1 :=
    binary_full_before_first (F atMax) (by rw [maxOrder]; dsimp [r]; omega)
  let M := catalecticant top s e P inDegree
  let M0 := M.map (MvPolynomial.eval atMax)
  have fullRank : M0.rank = r+1 :=
    (eval_catalecticant_rank top s e P inDegree atMax).trans largestFull
  obtain ⟨rows,cols,minor⟩ := exists_rank_minor M0
  let p := (M.submatrix rows cols).det
  have evalMinor (y : Chart → K) :
      MvPolynomial.eval y p = (((M.map (MvPolynomial.eval y)).submatrix rows cols).det) :=
    (MvPolynomial.eval y).map_det _
  have pNonzero : p ≠ 0 := by
    intro zero
    apply minor
    have comparison := evalMinor atMax
    rw [zero,map_zero] at comparison
    exact comparison.symm
  refine ⟨q*p,b,mul_ne_zero openNonzero pNonzero,positive,cutoff,?_⟩
  intro y hy
  rw [map_mul] at hy
  obtain ⟨hyOld,hyMinor⟩ := mul_ne_zero_iff.mp hy
  rw [evalMinor] at hyMinor
  have rankHigh : r+1 ≤ (M.map (MvPolynomial.eval y)).rank := calc
    r+1 = ((M.map (MvPolynomial.eval y)).submatrix rows cols).rank := by
      rw [Matrix.rank_of_det_ne_zero hyMinor,Fintype.card_fin,fullRank]
    _ ≤ _ := Matrix.rank_submatrix_le _ _ _
  change r+1 ≤ ((catalecticant top s e P inDegree).map (MvPolynomial.eval y)).rank at rankHigh
  rw [eval_catalecticant_rank] at rankHigh
  change r+1 ≤ binaryHilbert (F y) r at rankHigh
  have b_le : b ≤ firstBinaryOrder (F y) := by
    by_contra! smaller
    have rTail : firstBinaryOrder (F y) ≤ r := by dsimp [r]; omega
    have low := binary_tail_antitone (F y) (le_rfl : firstBinaryOrder (F y)≤firstBinaryOrder (F y))
      rTail rTail
    have originally := first_binary_missing (F y)
    dsimp [r] at rankHigh rTail low
    omega
  have exactOrder : firstBinaryOrder (F y) = b := le_antisymm (orderMax y hyOld) b_le
  refine ⟨hyOld,exactOrder,?_⟩
  intro t ht
  have shape := (binary_first_order_profile (F y) (nonzero y hyOld)).2.2.2.2 t ht
  rwa [exactOrder] at shape

/-- Apply the generic binary-order construction to the actual chart
family: its nonzero complementary traces are supplied by graph factorization. -/
theorem chart_selection_has_generic_binary_order [Infinite K] (top : H Vars K d →ₗ[K] K)
    (topNonzero : top ≠ 0) (s : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (q : MvPolynomial Chart K) (openNonzero : q ≠ 0)
    (selected : ∀ x : Chart → K, MvPolynomial.eval x q ≠ 0 →
      evaluatedVector e P x ≠ 0 ∧ evaluatedVector e P x ∈ grade top s ∧
      ∀ j, chartForms top (annihilatorForm x j) ∈
        linearKillers (gradedSource top topNonzero) (evaluatedVector e P x)) :
    ∃ (q' : MvPolynomial Chart K) (b : ℕ), q' ≠ 0 ∧ 0 < b ∧ 2*b≤d-s+2 ∧
      ∀ x : Chart → K, MvPolynomial.eval x q' ≠ 0 →
        MvPolynomial.eval x q ≠ 0 ∧ firstBinaryOrder (chartBinaryFamily top s e P x) = b ∧
        ∀ r≤d-s, binaryHilbert (chartBinaryFamily top s e P x) r =
          min (r+1) (min b (d-s-r+1)) := by
  apply exists_open_constant_binary_order top s e P q openNonzero
  intro x hx
  obtain ⟨nonzero,inGrade,kills⟩ := selected x hx
  exact binaryInverseForm_nonzero top x ⟨evaluatedVector e P x,inGrade⟩
    (fun eq => nonzero (congrArg Subtype.val eq)) (fun j => LinearMap.mem_ker.mp (kills j).2)

end

end KiwiLean.R402.GenericBinaryOrder
