import KiwiLean.R405.RotationJordan
import Mathlib.Dynamics.Minimal
import Mathlib.NumberTheory.Real.Irrational

/-! # The angle of an original nonperiodic rotation really is irrational
Couple the linearizing coordinate with original iterates, ruling out finite
order on the entire original component. Therefore an arbitrary invariant
embedded oval is a single *positive* circular level, rather than a finite-
order invariant family. -/
namespace KiwiLean.R405
open Set Function Complex
noncomputable section

theorem rotation_irrational_of_no_identity {X:Type*} (F:X→X) (q:X→ℂ)
    (inj:Injective q) (a:Circle) (rot:∀z,q (F z)=(a:ℂ)*q z)
    (non:∀n:ℕ,0<n → ∃z,F^[n] z≠z) :
    Irrational (Complex.arg (a:ℂ)/(2*Real.pi)) := by
  by_contra h
  obtain ⟨r,hr⟩:=exists_rat_of_not_irrational h
  have t2:2*Real.pi≠0:=by positivity
  have rd:(r.den:ℝ)≠0:=Nat.cast_ne_zero.mpr r.den_nz
  rw [Rat.cast_def] at hr
  have rel:(r.den:ℝ)*Complex.arg (a:ℂ)=(r.num:ℝ)*(2*Real.pi) := by
    have H := (div_eq_div_iff t2 rd).mp hr
    linear_combination H
  have tors:a^r.den=1 := by
    nth_rewrite 1 [←Circle.exp_arg a]
    rw [←Circle.exp_natCast_mul,rel,Circle.exp_int_mul_two_pi]
  have lift (z:X) (n:ℕ):q (F^[n] z)=(a:ℂ)^n*q z := by
    induction n with
    | zero=>simp
    | succ n ih=> rw [iterate_succ_apply',rot,ih,pow_succ',mul_assoc]
  obtain ⟨z,hz⟩:=non r.den r.den_pos
  exact hz (inj (by simpa only [←Circle.coe_pow,tors,Circle.coe_one,one_mul] using lift z r.den))

theorem nonperiodic_rotation_oval_level {X:Type*} [TopologicalSpace X] (F:X→X)
    (q:X→ℂ) (cont:Continuous q) (inj:Injective q) (a:Circle) (rot:∀z,q (F z)=(a:ℂ)*q z)
    (non:∀n:ℕ,0<n → ∃z,F^[n] z≠z) (K:Circle→X) (hc:Continuous K) (hi:Injective K)
    (inv:MapsTo F (range K) (range K)) :
    ∃R:ℝ,0<R ∧ range (q ∘ K)=Metric.sphere 0 R := by
  refine irrational_rotation_jordan (cont.comp hc) (inj.comp hi) _ 
    (rotation_irrational_of_no_identity F q inj a rot non) ?_
  rintro w ⟨t,rfl⟩
  obtain ⟨u,hu⟩:=inv (mem_range_self t)
  exact ⟨u,by rw [Function.comp_apply,hu,rot,Circle.exp_arg];rfl⟩

#print axioms rotation_irrational_of_no_identity
#print axioms nonperiodic_rotation_oval_level
end
end KiwiLean.R405
