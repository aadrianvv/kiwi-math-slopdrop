import KiwiLean.R405.FlatDivisorMultiplier
/-! # A genuine affine rational differential multiplier
For the exact cone weights of a flat orbifold, the original reduced rational
map transforms the unscaled polynomial N-differential by a nonzero constant.
Points at infinity are included in the homogeneous divisor (not artificially
declared to be ordinary). The derivative equality holds even at finite
branch points, provided the target is finite. -/
namespace KiwiLean.R405.FlatDifferential
open Set Polynomial
open scoped OnePoint Polynomial
noncomputable section
local notation "S" => OnePoint ℂ

def affineMap (p:GenuineRationalPair) (z:ℂ):ℂ:=p.P.eval z/p.Q.eval z

theorem evaluate_target_word (p:GenuineRationalPair) (T:Finset S) (a:S→ℕ)
    (z:ℂ) (nz:p.Q.eval z≠0):
    (word T a (fiberPolynomial p.P p.Q)).eval z=
       (p.Q.eval z)^(∑w∈T,a w)*(word T a factor).eval (affineMap p z):=by
  classical
  have one (w:S):(fiberPolynomial p.P p.Q w).eval z=
       p.Q.eval z*(factor w).eval (affineMap p z):=by
    cases w using OnePoint.rec with
    | infty=>simp [fiberPolynomial,factor]
    | coe w=>
      change (p.P-C w*p.Q).eval z=p.Q.eval z*(X-C w).eval (affineMap p z)
      simp only [eval_sub,eval_mul,eval_C,eval_X,affineMap]
      field_simp
  simp only [word,eval_prod,eval_pow,one,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

/-- No prescribed metric factor is assumed. The multiplier is obtained by
factorization of the Wronskian and of the literal equations of the fibers. -/
theorem original_flat_differential (p:GenuineRationalPair) (u:S→ℕ)
    (fin:(marks u).Finite) (pos:∀z,0<u z) (flatChi:orbChi u fin=0)
    (flat:∀z,u (p.f z)=p.e z*u z):
    let T:=fin.toFinset
    let N:=∏w∈T,u w
    let D:=word T (debit N u) factor
    0<N ∧ D≠0 ∧ ∃c:ℂ,c≠0 ∧ ∀z,p.Q.eval z≠0 →
       (deriv (affineMap p) z)^N*D.eval z=c*D.eval (affineMap p z):=by
  classical
  let T:=fin.toFinset
  let N:=∏w∈T,u w
  let D:=word T (debit N u) factor
  have off (z:S) (hz:z∉T):u z=1:=by
    by_contra ne
    exact hz (fin.mem_toFinset.mpr ne)
  obtain ⟨pn,dv⟩:=common_weight_scale u T pos off
  obtain ⟨c,cn,poly⟩:=divisor_polynomial_identity p u T pos off N dv flat
  refine ⟨pn,word_nonzero factor_nonzero,c,cn,?_⟩
  intro z nz
  have wd:deriv (affineMap p) z=(branchPolynomial p.P p.Q).eval z/(p.Q.eval z)^2:=
    (affine_derivative_read p.P p.Q nz).hasDerivAt.deriv
  have h:=congrArg (Polynomial.eval z) poly
  simp only [eval_mul,eval_pow,eval_C,evaluate_target_word p T (debit N u) z nz] at h
  have sum:(∑w∈T,debit N u w)=2*N:=exact_degree_from_euler u fin pos N dv flatChi
  rw [sum, pow_mul] at h
  rw [wd,div_pow,div_mul_eq_mul_div]
  apply (div_eq_iff (pow_ne_zero _ (pow_ne_zero 2 nz))).mpr
  change _=c*D.eval (affineMap p z)*_
  change _=c*((p.Q.eval z^2)^N*D.eval (affineMap p z)) at h
  linear_combination h

#print axioms evaluate_target_word
#print axioms original_flat_differential
end
end KiwiLean.R405.FlatDifferential