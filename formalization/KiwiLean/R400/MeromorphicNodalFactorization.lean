import KiwiLean.R400.PeriodicStripLog
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# R400: from the meromorphic divisor to the nodal quotient

The signed divisor produces one factor per zero, **with multiplicity**, and
one denominator factor per marked simple pole. The remaining analytic
function is nowhere zero; on a convex open domain it is an exponential.
The factorization holds on punctured neighborhoods, without a convention
for the values at the poles. Off the poles it holds pointwise wherever
the given representative is continuous.
-/

open Filter Set Polynomial
open scoped BigOperators ContinuousMap Topology

namespace KiwiLean.R400

/-- The positive order at a point is the number of copies of that root. -/
def positiveDivisorRoots (support : Finset ℂ) (order : ℂ → ℤ) :
    Finset (Σ a : ℂ, Fin (order a).toNat) :=
  support.sigma (fun a => (Finset.univ : Finset (Fin (order a).toNat)))

/-- Every copy of a root occurring in the support is present. -/
theorem mem_positiveDivisorRoots {support : Finset ℂ} {order : ℂ → ℤ}
    {i : Σ a : ℂ, Fin (order a).toNat} :
    i ∈ positiveDivisorRoots support order ↔ i.1 ∈ support := by
  simp [positiveDivisorRoots]

/-- The numerator is exactly the product with positive multiplicities. -/
theorem positiveDivisorNodal_eq_prod (support : Finset ℂ) (order : ℂ → ℤ) :
    (Lagrange.nodal (positiveDivisorRoots support order) Sigma.fst : ℂ[X]) =
      ∏ a ∈ support, (X - C a) ^ (order a).toNat := by
  rw [Lagrange.nodal_eq, positiveDivisorRoots, Finset.prod_sigma]
  apply Finset.prod_congr rfl
  intro a _
  simp

/-- The degree of the monic numerator counts roots with multiplicity. -/
theorem positiveDivisorNodal_natDegree (support : Finset ℂ) (order : ℂ → ℤ) :
    (Lagrange.nodal (positiveDivisorRoots support order) Sigma.fst : ℂ[X]).natDegree =
      ∑ a ∈ support, (order a).toNat := by
  rw [Lagrange.natDegree_nodal, positiveDivisorRoots, Finset.card_sigma]
  simp

private theorem signedPower_eq_quotient (z : ℂ) (n : ℤ) :
    z ^ n = z ^ n.toNat / z ^ (-n).toNat := by
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp
  · simp [zpow_neg, div_eq_mul_inv]

/-- The signed finite product is the nodal numerator divided by the
polynomial for the actual marked simple poles. -/
theorem signedDivisorProduct_eq_simplePoleNodal (support marks : Finset ℂ)
    (order : ℂ → ℤ)
    (supported : ∀ a ∉ support, order a = 0)
    (simpleAtMarks : ∀ a ∈ marks, order a = -1)
    (noOtherPoles : ∀ a ∉ marks, 0 ≤ order a)
    (z : ℂ) :
    (∏ᶠ a : ℂ, (fun w : ℂ => (w - a) ^ order a)) z =
      (Lagrange.nodal (positiveDivisorRoots support order) Sigma.fst).eval z /
        (Lagrange.nodal marks id).eval z := by
  classical
  have frozenSupport : Function.mulSupport (fun a w : ℂ => (w - a) ^ order a) ⊆
      (support : Set ℂ) := by
    intro a inMulSupport
    by_contra outside
    have outside' : a ∉ support := outside
    apply inMulSupport
    funext w
    simp [supported a outside']
  have marksInSupport : marks ⊆ support := by
    intro a marked
    by_contra outside
    have impossible := (supported a outside).symm.trans (simpleAtMarks a marked)
    norm_num at impossible
  have negativeProd : (∏ a ∈ support, (z - a) ^ (-(order a)).toNat) =
      ∏ a ∈ marks, (z - a) := by
    calc
      _ = ∏ a ∈ marks, (z - a) ^ (-(order a)).toNat := by
        symm
        apply Finset.prod_subset marksInSupport
        intro a _ unmarked
        rw [Int.toNat_of_nonpos (neg_nonpos.mpr (noOtherPoles a unmarked)), pow_zero]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro a marked
        simp [simpleAtMarks a marked]
  rw [finprod_eq_prod_of_mulSupport_subset _ frozenSupport, Finset.prod_apply,
    positiveDivisorNodal_eq_prod, Polynomial.eval_prod, Lagrange.eval_nodal]
  simp_rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    id_eq, signedPower_eq_quotient]
  rw [Finset.prod_div_distrib, negativeProd]

/-- The specific quotient used in the circle and residue arguments. -/
noncomputable def simplePoleNodalFactor (unit : ℂ → ℂ) (numerator : ℂ[X])
    (marks : Finset ℂ) (z : ℂ) : ℂ :=
  unit z * numerator.eval z / (Lagrange.nodal marks id).eval z

/-- Extract the analytic unit and retain precisely the signed divisor and
the marked simple-pole multiplicities. No pointwise equality at poles
is assumed or inferred. -/
theorem exists_analytic_unit_simplePoleNodal {U : Set ℂ} {M : ℂ → ℂ}
    (meromorphic : MeromorphicOn M U)
    (finiteOrder : ∀ a : U, meromorphicOrderAt M a ≠ ⊤)
    (finiteDivisor : (MeromorphicOn.divisor M U).support.Finite)
    (marks : Finset ℂ)
    (simpleAtMarks : ∀ a ∈ marks, MeromorphicOn.divisor M U a = -1)
    (noOtherPoles : ∀ a ∉ marks, 0 ≤ MeromorphicOn.divisor M U a) :
    ∃ unit : ℂ → ℂ, AnalyticOnNhd ℂ unit U ∧ (∀ z ∈ U, unit z ≠ 0) ∧
      M =ᶠ[codiscreteWithin U] simplePoleNodalFactor unit
        (Lagrange.nodal
          (positiveDivisorRoots finiteDivisor.toFinset (MeromorphicOn.divisor M U)) Sigma.fst)
        marks := by
  classical
  obtain ⟨unit, unitAnalytic, unitNonzero, factor⟩ :=
    meromorphic.extract_zeros_poles finiteOrder finiteDivisor
  refine ⟨unit, unitAnalytic, fun z inU => unitNonzero ⟨z, inU⟩, ?_⟩
  have outsideSupport (a : ℂ) (outside : a ∉ finiteDivisor.toFinset) :
      MeromorphicOn.divisor M U a = 0 := by
    by_contra h
    exact outside (finiteDivisor.mem_toFinset.mpr h)
  filter_upwards [factor] with z eqAt
  change M z =
    ((∏ᶠ a : ℂ, (fun w : ℂ => (w - a) ^ MeromorphicOn.divisor M U a)) z) * unit z at eqAt
  rw [eqAt, signedDivisorProduct_eq_simplePoleNodal finiteDivisor.toFinset marks
    (MeromorphicOn.divisor M U) outsideSupport simpleAtMarks noOtherPoles z]
  unfold simplePoleNodalFactor
  rw [mul_comm (_ / _) _, mul_div_assoc]

/-- An analytic nonvanishing function on a nonempty convex open complex
domain has an analytic logarithm. The exponential covering first gives
a continuous lift; the local principal-log comparison upgrades it. -/
theorem exists_analytic_log_on_convex_open {U : Set ℂ} (openSet : IsOpen U)
    (convex : Convex ℝ U) (nonempty : U.Nonempty) {unit : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ unit U) (nonzero : ∀ z ∈ U, unit z ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L U ∧ EqOn (fun z => Complex.exp (L z)) unit U := by
  classical
  obtain ⟨a, aIn⟩ := nonempty
  let anchor : U := ⟨a, aIn⟩
  let _ : ContractibleSpace U := convex.contractibleSpace ⟨a, aIn⟩
  let _ : LocallyPathConnectedSpace U := openSet.locallyPathConnectedSpace
  let restricted : C(U, ℂ) :=
    ⟨fun z => unit z, continuousOn_iff_continuous_domRestrict.1 analytic.continuousOn⟩
  have initial : Complex.exp (Complex.log (unit a)) = restricted anchor :=
    Complex.exp_log (nonzero a aIn)
  have allowed (z : U) : restricted z ∈ ({0} : Set ℂ)ᶜ := by
    change unit (z : ℂ) ∉ ({0} : Set ℂ)
    exact fun h => nonzero _ z.property (Set.mem_singleton_iff.1 h)
  obtain ⟨lift, ⟨_, lifted⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts restricted initial allowed
  let L (z : ℂ) := if hz : z ∈ U then lift ⟨z, hz⟩ else 0
  have continuous : ContinuousOn L U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert lift.continuous using 1
    funext z
    simp [L, z.property]
  have represents : EqOn (fun z => Complex.exp (L z)) unit U := by
    intro z zIn
    have atZ : Complex.exp (lift ⟨z, zIn⟩) = unit z := congrFun lifted ⟨z, zIn⟩
    simpa [L, zIn] using atZ
  exact ⟨L, analyticOnNhd_of_continuous_log_lift openSet analytic continuous represents,
    represents⟩

/-- A codiscrete identity on an open set restricts to the punctured
ordinary neighborhood of each point of that set. -/
theorem punctured_eq_of_codiscrete_open {U : Set ℂ} (openSet : IsOpen U)
    {f g : ℂ → ℂ} (equation : f =ᶠ[codiscreteWithin U] g) {z : ℂ} (zIn : z ∈ U) :
    f =ᶠ[𝓝[≠] z] g := by
  have near := eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.1 equation z zIn
  have inside : ∀ᶠ w in 𝓝[≠] z, w ∈ U := nhdsWithin_le_nhds (openSet.mem_nhds zIn)
  filter_upwards [near, inside] with w implication wIn
  exact implication wIn

/-- At a non-pole, continuity of the given representative turns the
punctured factorization into a pointwise identity. -/
theorem simplePoleNodal_eq_at_continuous_nonpole {M unit : ℂ → ℂ} {N : ℂ[X]}
    {marks : Finset ℂ} {z : ℂ} (outsideMarks : z ∉ marks)
    (continuousM : ContinuousAt M z) (continuousUnit : ContinuousAt unit z)
    (near : M =ᶠ[𝓝[≠] z] simplePoleNodalFactor unit N marks) :
    M z = simplePoleNodalFactor unit N marks z := by
  have denominator : (Lagrange.nodal marks id).eval z ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro a marked same
    apply outsideMarks
    simpa [same] using marked
  have continuousFactor : ContinuousAt (simplePoleNodalFactor unit N marks) z :=
    (continuousUnit.mul N.continuous.continuousAt).div
      (Lagrange.nodal marks id).continuous.continuousAt denominator
  exact tendsto_nhds_unique (continuousM.tendsto.mono_left nhdsWithin_le_nhds)
    ((continuousFactor.tendsto.mono_left nhdsWithin_le_nhds).congr' near.symm)

/-- The §4 log–nodal factorization on a convex open complex domain.
The codiscrete version gives punctured identities even at the marks;
the pointwise identity off the marks needs continuity of the input
representative at the point in question. -/
theorem exists_log_simplePoleNodal {U : Set ℂ} (openSet : IsOpen U)
    (convex : Convex ℝ U) (nonempty : U.Nonempty) {M : ℂ → ℂ}
    (meromorphic : MeromorphicOn M U)
    (finiteOrder : ∀ a : U, meromorphicOrderAt M a ≠ ⊤)
    (finiteDivisor : (MeromorphicOn.divisor M U).support.Finite)
    (marks : Finset ℂ)
    (simpleAtMarks : ∀ a ∈ marks, MeromorphicOn.divisor M U a = -1)
    (noOtherPoles : ∀ a ∉ marks, 0 ≤ MeromorphicOn.divisor M U a) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L U ∧
      let N := Lagrange.nodal
        (positiveDivisorRoots finiteDivisor.toFinset (MeromorphicOn.divisor M U)) Sigma.fst
      let factor := simplePoleNodalFactor (fun z => Complex.exp (L z)) N marks
      (M =ᶠ[codiscreteWithin U] factor) ∧
      (∀ z ∈ U, M =ᶠ[𝓝[≠] z] factor) ∧
      (∀ z ∈ U, z ∉ marks → ContinuousAt M z → M z = factor z) := by
  obtain ⟨unit, unitAnalytic, unitNonzero, factor⟩ :=
    exists_analytic_unit_simplePoleNodal meromorphic finiteOrder finiteDivisor marks
      simpleAtMarks noOtherPoles
  obtain ⟨L, analyticL, represents⟩ :=
    exists_analytic_log_on_convex_open openSet convex nonempty unitAnalytic unitNonzero
  refine ⟨L, analyticL, ?_⟩
  dsimp only
  have factorExp :
      M =ᶠ[codiscreteWithin U] simplePoleNodalFactor (fun z => Complex.exp (L z))
        (Lagrange.nodal
          (positiveDivisorRoots finiteDivisor.toFinset (MeromorphicOn.divisor M U)) Sigma.fst)
        marks := by
    filter_upwards [factor, self_mem_codiscreteWithin U] with z equality inU
    simpa only [simplePoleNodalFactor, represents inU] using equality
  have punctured (z : ℂ) (inU : z ∈ U) :=
    punctured_eq_of_codiscrete_open openSet factorExp inU
  refine ⟨factorExp, punctured, ?_⟩
  intro z inU notMark continuousM
  exact simplePoleNodal_eq_at_continuous_nonpole notMark continuousM
    (Complex.continuous_exp.continuousAt.comp (analyticL z inU).continuousAt) (punctured z inU)

end KiwiLean.R400
