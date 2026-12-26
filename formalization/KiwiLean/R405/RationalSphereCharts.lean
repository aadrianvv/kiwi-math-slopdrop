import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic

/-! # The two original target charts and genuine finite fibers of a rational map
Finite input is evaluated as (P(z):Q(z)). The input at infinity uses the true
leading homogeneous coordinates in the same degree n. Reflection of both
polynomials, not omission of infinity, gives the reciprocal input chart. These
identities persist under iteration through poles. -/
namespace KiwiLean.R405
open Set Filter Function Topology Polynomial
open scoped OnePoint Polynomial
noncomputable section

def projectiveValue (a b:ℂ) : OnePoint ℂ := if b=0 then ∞ else ↑(a/b)
def inverseParameter (t:ℂ) : OnePoint ℂ := if t=0 then ∞ else ↑t⁻¹
def sphereRational (n:ℕ) (P Q:ℂ[X]) (z:OnePoint ℂ) : OnePoint ℂ :=
  z.elim (projectiveValue (P.coeff n) (Q.coeff n)) (fun w => projectiveValue (P.eval w) (Q.eval w))

theorem projectiveValue_scale {t : ℂ} (ht:t≠0) (a b:ℂ) : projectiveValue (a*t) (b*t)=projectiveValue a b := by
  by_cases hb:b=0
  · simp [projectiveValue,hb]
  · simp [projectiveValue,hb,ht,mul_div_mul_right _ _ ht]

theorem reflected_eval {n:ℕ} (P:ℂ[X]) (hP:P.natDegree≤n) {t:ℂ} (ht:t≠0) :
    (reflect n P).eval t=P.eval t⁻¹*t^n := by
  let : Invertible (t⁻¹) := invertibleOfNonzero (inv_ne_zero ht)
  have H := eval₂_reflect_mul_pow (RingHom.id ℂ) t⁻¹ n P hP
  simp only [invOf_eq_inv,inv_inv,eval₂_id,inv_pow] at H
  rw [← H,mul_assoc,inv_mul_cancel₀ (pow_ne_zero n ht),mul_one]

theorem reflected_eval_zero (n:ℕ) (P:ℂ[X]) : (reflect n P).eval 0=P.coeff n := by
  rw [←coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero]

theorem rational_reciprocal_chart (n:ℕ) (P Q:ℂ[X]) (hP:P.natDegree≤n) (hQ:Q.natDegree≤n) (t:ℂ) :
    sphereRational n P Q (inverseParameter t)=projectiveValue ((reflect n P).eval t) ((reflect n Q).eval t) := by
  by_cases ht:t=0
  · subst t; simp [sphereRational,inverseParameter,reflected_eval_zero]
  · rw [show inverseParameter t=↑t⁻¹ from by simp [inverseParameter,ht],
      reflected_eval P hP ht,reflected_eval Q hQ ht,projectiveValue_scale (pow_ne_zero n ht)]
    rfl

theorem affine_rational_finite (P Q:ℂ[X]) (hQ:Q≠0) (hP:∀ c:ℂ, P≠C c*Q)
    (w:OnePoint ℂ) : ((fun z => projectiveValue (P.eval z) (Q.eval z)) ⁻¹' {w}).Finite := by
  cases w using OnePoint.rec with
  | infty =>
    apply (finite_setOfPred_isRoot hQ).subset
    intro z h
    change projectiveValue (P.eval z) (Q.eval z)=∞ at h
    by_contra hn
    simp [projectiveValue,show Q.eval z≠0 from hn] at h
  | coe c =>
    apply (finite_setOfPred_isRoot (sub_ne_zero.mpr (hP c))).subset
    intro z h
    change projectiveValue (P.eval z) (Q.eval z)=(c:OnePoint ℂ) at h
    change (P-C c*Q).eval z=0
    by_cases hz:Q.eval z=0
    · simp [projectiveValue,hz] at h
    · have he : P.eval z / Q.eval z=c := OnePoint.coe_injective (by simpa [projectiveValue,hz] using h)
      simpa only [eval_sub,eval_mul,eval_C,sub_eq_zero] using (div_eq_iff hz).mp he

theorem sphere_rational_finite_iters (n:ℕ) (P Q:ℂ[X]) (hQ:Q≠0) (hP:∀ c:ℂ, P≠C c*Q)
    (j:ℕ) (w:OnePoint ℂ) : ((sphereRational n P Q)^[j] ⁻¹' {w}).Finite := by
  let f := sphereRational n P Q
  have hf (x:OnePoint ℂ) : (f ⁻¹' {x}).Finite := by
    refine ((affine_rational_finite P Q hQ hP x).image (some : ℂ→OnePoint ℂ) |>.insert ∞).subset ?_
    intro z hz
    cases z using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe z => exact Or.inr ⟨z,hz,rfl⟩
  let : Filter.TendstoCofinite f := (Filter.tendstoCofinite_iff_finite_preimage_singleton f).mpr hf
  have H (k:ℕ) : Filter.TendstoCofinite (f^[k]) := by
    induction k with
    | zero => exact Filter.TendstoCofinite.id
    | succ k ih => rw [Function.iterate_succ]; let : Filter.TendstoCofinite (f^[k]) := ih; infer_instance
  exact (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mp (H j) w

/-- An actual spherical analytic germ represented by a true finite or inverse
parameter, not by arbitrary finite values at poles. -/
def SphericalAnalyticLift (D:ℂ→OnePoint ℂ) : Prop :=
  ∃ u:ℂ→ℂ, AnalyticAt ℂ u 0 ∧
    ((D =ᶠ[𝓝 0] fun t => (u t:OnePoint ℂ)) ∨ D =ᶠ[𝓝 0] inverseParameter ∘ u)

theorem analytic_projective_pair {A B:ℂ→ℂ} (hA:AnalyticAt ℂ A 0) (hB:AnalyticAt ℂ B 0)
    (hAB:A 0≠0 ∨ B 0≠0) : SphericalAnalyticLift (fun t => projectiveValue (A t) (B t)) := by
  by_cases h:B 0=0
  · have a : A 0≠0 := hAB.resolve_right (not_not.mpr h)
    refine ⟨fun z => B z / A z,hB.fun_div hA a,Or.inr ?_⟩
    filter_upwards [hA.continuousAt.eventually_ne a] with z hz
    by_cases hb:B z=0
    · simp [projectiveValue,inverseParameter,hb]
    · simp [projectiveValue,inverseParameter,hb,hz]
  · refine ⟨fun z => A z / B z,hA.fun_div hB h,Or.inl ?_⟩
    filter_upwards [hB.continuousAt.eventually_ne h] with z hz
    simp [projectiveValue,hz]

theorem rational_on_spherical_lift (n:ℕ) (P Q:ℂ[X]) (hP:P.natDegree≤n) (hQ:Q.natDegree≤n)
    (hno:∀ z:ℂ,P.eval z≠0 ∨ Q.eval z≠0) (htop:P.coeff n≠0 ∨ Q.coeff n≠0)
    {D:ℂ→OnePoint ℂ} (hD:SphericalAnalyticLift D) :
    SphericalAnalyticLift (sphereRational n P Q ∘ D) := by
  obtain ⟨u,hu,h|h⟩ := hD
  · obtain ⟨v,hv,he⟩ := analytic_projective_pair (hu.aeval_polynomial P) (hu.aeval_polynomial Q) (hno (u 0))
    have E : sphereRational n P Q ∘ D =ᶠ[𝓝 0] fun z => projectiveValue (P.eval (u z)) (Q.eval (u z)) :=
      h.mono fun _ eq => congrArg (sphereRational n P Q) eq
    exact ⟨v,hv,he.imp E.trans E.trans⟩
  · let A := reflect n P
    let B := reflect n Q
    have H : A.eval (u 0)≠0 ∨ B.eval (u 0)≠0 := by
      by_cases hz:u 0=0
      · simpa only [A,B,hz,reflected_eval_zero] using htop
      · simp only [A,B,reflected_eval P hP hz,reflected_eval Q hQ hz,ne_eq,mul_eq_zero,
          pow_ne_zero n hz,or_false]
        exact hno _
    obtain ⟨v,hv,he⟩ := analytic_projective_pair (hu.aeval_polynomial A) (hu.aeval_polynomial B) H
    have e : sphereRational n P Q ∘ D =ᶠ[𝓝 0] fun z => projectiveValue (A.eval (u z)) (B.eval (u z)) := by
      filter_upwards [h] with z eq
      exact (congrArg (sphereRational n P Q) eq).trans (rational_reciprocal_chart n P Q hP hQ _)
    exact ⟨v,hv,he.imp (fun H => e.trans H) (fun H => e.trans H)⟩

#print axioms sphere_rational_finite_iters
#print axioms rational_on_spherical_lift
end
end KiwiLean.R405
