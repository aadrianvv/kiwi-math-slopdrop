import KiwiLean.R405.FlatDivisorPolynomial
/-! # Both global divisor charts and their exact local cone exponents
A finite marked point contributes z−w in the usual affine coordinate, and
1−w t in the reciprocal chart. The infinity mark contributes t in the
reciprocal chart; no regularity of infinity is assumed. -/
namespace KiwiLean.R405.FlatDifferential
open Set Polynomial
open scoped OnePoint Polynomial
noncomputable section
local notation "S" => OnePoint ℂ

def inverseFactor (w:S):ℂ[X]:=w.elim X (fun v=>1-C v*X)

theorem ordered_chart_word (T:Finset S) (a:S→ℕ) (t:ℂ) (nz:t≠0):
    (word T a inverseFactor).eval t=t^(∑w∈T,a w)*(word T a factor).eval t⁻¹:=by
  classical
  have one (w:S):(inverseFactor w).eval t=t*(factor w).eval t⁻¹:=by
    cases w using OnePoint.rec with
    | infty=>simp [inverseFactor,factor]
    | coe w=>
      change (1-C w*X).eval t=t*(X-C w).eval t⁻¹
      simp only [eval_sub,eval_mul,eval_C,eval_X,eval_one,mul_sub,mul_inv_cancel₀ nz,mul_comm w t]
  simp only [word,eval_prod,eval_pow,one,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem point_factorization (T:Finset S) (a:S→ℕ) (off:∀w,w∉T→a w=0)
    (f:S→ℂ[X]) (v:S):
    ∃A:ℂ[X],word T a f=(f v)^(a v)*A ∧
       ∀z:ℂ,(∀w:S,w≠v→(f w).eval z≠0)→A.eval z≠0:=by
  classical
  refine ⟨word (T.erase v) a f,?_,?_⟩
  · by_cases hv:v∈T
    · exact (Finset.mul_prod_erase T (fun w=>f w^a w) hv).symm
    · simp [word,Finset.erase_eq_of_notMem hv,off v hv]
  · intro z nz
    simp only [word,eval_prod,eval_pow]
    exact Finset.prod_ne_zero_iff.mpr fun w hw=>pow_ne_zero _ (nz w (Finset.mem_erase.mp hw).1)

theorem finite_chart_cone_factor (T:Finset S) (a:S→ℕ) (off:∀w,w∉T→a w=0)
    (v:ℂ):∃A:ℂ[X],word T a factor=(X-C v)^(a v)*A ∧ A.eval v≠0:=by
  obtain ⟨A,eq,r⟩:=point_factorization T a off factor (v:S)
  refine ⟨A,eq,r v ?_⟩
  intro w ne
  cases w using OnePoint.rec with
  | infty=>simp [factor]
  | coe w=>
    change (X-C w).eval v≠0
    simpa only [eval_sub,eval_X,eval_C,sub_ne_zero] using fun e:v=w=>ne (congrArg ((↑):ℂ→S) e.symm)

theorem reciprocal_chart_cone_factor (T:Finset S) (a:S→ℕ) (off:∀w,w∉T→a w=0):
    ∃A:ℂ[X],word T a inverseFactor=X^(a ∞)*A ∧ A.eval 0≠0:=by
  obtain ⟨A,eq,r⟩:=point_factorization T a off inverseFactor ∞
  refine ⟨A,eq,r 0 ?_⟩
  intro w ne
  cases w using OnePoint.rec with
  | infty=>exact (ne rfl).elim
  | coe w=>simp [inverseFactor]

theorem actual_debit_lt (N:ℕ) (pos:0<N) (u:S→ℕ) (up:∀w,0<u w)
    (dv:∀w,u w∣N) (w:S):debit N u w<N:=by
  have le:=Nat.le_of_dvd pos (dv w)
  have :=Nat.div_pos le (up w)
  change N-N/u w<N
  omega

#print axioms ordered_chart_word
#print axioms finite_chart_cone_factor
#print axioms reciprocal_chart_cone_factor
#print axioms actual_debit_lt
end
end KiwiLean.R405.FlatDifferential