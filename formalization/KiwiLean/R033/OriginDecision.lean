import KiwiLean.R033.CompactDecision
import KiwiLean.R033.DegreeDrop
/-! A true zero atom at the constant term makes both strict positivity
tests fail. Only a *strictly* positive near-zero constant can cause an
origin error. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
theorem origin_only_exception (u:ℕ→ℝ)(n:ℕ){r δ:ℝ}(r0:0≤r)(_dp:0<δ)
    (changed:¬((∀x:ℝ,|x|≤r→0<(kac (n+1) u).eval x)↔0<u 0)):
    δ≤compactRemainder u 1 (n+1) r ∨ u 0∈Ioc 0 δ:=by
  have E:(kac (n+1) u).eval 0=u 0:=by
    rw [←Polynomial.coeff_zero_eq_eval_zero,kac_coeff,ite_eq_left (Nat.zero_lt_succ n)]
  have U(x:ℝ):(kac 1 u).eval x=u 0:=by simp [kac_eval]
  by_cases b:δ≤compactRemainder u 1 (n+1) r
  · exact Or.inl b
  right
  have e:0<u 0:=by
    by_contra a
    apply changed;constructor
    · intro s;exact E ▸ s 0 (by simpa using r0)
    · intro h;exact (a h).elim
  refine ⟨e,?_⟩
  by_contra! h
  apply changed;constructor
  · intro _;exact e
  · intro _ x hx
    have H:=compact_remainder_osc u (show 1≤n+1 by omega) hx
    rw [U] at H
    linarith only [(abs_le.mp H).1,not_le.mp b,h]
#print axioms origin_only_exception
end KiwiLean.R033
