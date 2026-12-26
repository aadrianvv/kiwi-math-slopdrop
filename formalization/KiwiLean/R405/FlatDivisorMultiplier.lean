import KiwiLean.R405.FlatDivisorPolynomial
import KiwiLean.R405.OrbifoldDefect
import KiwiLean.R405.RationalRegularFibers
/-! # The constant differential multiplier is forced by the literal numerator and denominator
The calculation works in the affine chart for an arbitrary finite collection
of cone singularities, including an infinity mark. A zero Euler sum gives the
exact exponent 2N. No harmonic continuation, invariant metric, or Jacobian
formula is assumed to manufacture the multiplier. -/
namespace KiwiLean.R405.FlatDifferential
open Set Filter Function Topology Polynomial
open scoped OnePoint Polynomial
noncomputable section
local notation "S" => OnePoint ℂ

theorem divisor_polynomial_identity (p:GenuineRationalPair) (u:S→ℕ) (T:Finset S)
    (pos:∀z,0<u z) (off:∀z,z∉T→u z=1) (N:ℕ) (dv:∀z,u z∣N)
    (flat:∀z,u (p.f z)=p.e z*u z):
    ∃c:ℂ,c≠0 ∧ branchPolynomial p.P p.Q^N * word T (debit N u) factor =
       C c*word T (debit N u) (fiberPolynomial p.P p.Q) :=by
  classical
  let W:=branchPolynomial p.P p.Q
  let a:=debit N u
  let tar:=fiberPolynomial p.P p.Q
  have Wn:W≠0:=branchPolynomial_nonzero p.n (by have :=p.degree_ge;omega) p.P p.Q p.top p.no_common
  have tn:∀v,tar v≠0:=fun v=>fiberPolynomial_nonzero p.P p.Q v p.qne p.nonconstant
  have ao (t:S) (ht:t∉T):a t=0:=by simp [a,debit,off t ht]
  apply same_orders_constant
    (W^N*word T a factor) (word T a tar) (mul_ne_zero (pow_ne_zero _ Wn) (word_nonzero factor_nonzero)) (word_nonzero tn)
  intro z
  have Worder:∀k:ℕ,(W^k).rootMultiplicity z=k*W.rootMultiplicity z:=by
    intro k;induction k with
    | zero=>simp
    | succ k ih=>rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Wn) Wn),ih,Nat.succ_mul]
  have ordD:(word T a factor).rootMultiplicity z=a z*1:=by
    apply supported_word_order _ _ ao _ factor_nonzero
    · rintro w rfl;exact rootMultiplicity_X_sub_C_self
    · intro w ne
      cases w using OnePoint.rec with
      | infty=>simp [factor]
      | coe w=>exact rootMultiplicity_eq_zero (fun e=>ne (congrArg ((↑):ℂ→S) (root_X_sub_C.mp e)))
  have ordT:(word T a tar).rootMultiplicity z=a (p.f z)*p.e z:=by
    apply supported_word_order _ _ ao _ tn
    · rintro w rfl;rfl
    · intro w ne
      exact rootMultiplicity_eq_zero (fun r=>ne ((affine_fiber_iff p.n p.P p.Q w z p.no_common).mpr r).symm)
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Wn) (word_nonzero factor_nonzero)),Worder,ordD,mul_one,ordT]
  have wv:p.e z-1=W.rootMultiplicity z:=finite_branch_debit p.n p.P p.Q z p.qne p.nonconstant p.no_common
  rw [←wv]
  exact flat_debit_balance p u N pos dv flat z

theorem common_weight_scale (u:S→ℕ) (T:Finset S) (pos:∀z,0<u z) (off:∀z,z∉T→u z=1) :
    0<∏w∈T,u w ∧ ∀z,u z∣∏w∈T,u w:=by
  classical
  refine ⟨Finset.prod_pos (fun z _=>pos z),?_⟩
  intro z
  by_cases hz:z∈T
  · exact Finset.dvd_prod_of_mem _ hz
  · rw [off z hz];exact one_dvd _

theorem exact_degree_from_euler (u:S→ℕ) (fin:(marks u).Finite)
    (pos:∀z,0<u z) (N:ℕ) (dv:∀z,u z∣N) (flatChi:orbChi u fin=0):
    (∑w∈fin.toFinset,debit N u w)=2*N:=by
  classical
  have one (w:S):((debit N u w:ℕ):ℝ)=(N:ℝ)*(1-1/(u w:ℝ)):=by
    have nd:(u w:ℝ)≠0:=by exact_mod_cast (pos w).ne'
    have h:((N/u w:ℕ):ℝ)*(u w:ℝ)=(N:ℝ):=by exact_mod_cast Nat.div_mul_cancel (dv w)
    have div:((N/u w:ℕ):ℝ)=(N:ℝ)/(u w:ℝ):=(eq_div_iff nd).mpr h
    rw [debit,Nat.cast_sub (Nat.div_le_self _ _),div]
    ring
  change 2-(∑w∈fin.toFinset,(1-1/(u w:ℝ)))=0 at flatChi
  have tot:(∑w∈fin.toFinset,((debit N u w:ℕ):ℝ))=(2:ℝ)*N:=by
    simp_rw [one]
    rw [←Finset.mul_sum]
    rw [show (∑w∈fin.toFinset,(1-1/(u w:ℝ)))=2 from (sub_eq_zero.mp flatChi).symm,mul_comm]
  exact_mod_cast tot

#print axioms divisor_polynomial_identity
#print axioms exact_degree_from_euler
end
end KiwiLean.R405.FlatDifferential