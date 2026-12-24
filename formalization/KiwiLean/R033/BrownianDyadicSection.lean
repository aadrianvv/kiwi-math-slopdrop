import KiwiLean.R033.BrownianWindow
import KiwiLean.R033.BrownianHeight
import KiwiLean.R033.DyadicUtilities
import KiwiLean.R033.IndependentWindows
import KiwiLean.R033.SectionInput
/-! Full single-block conditional domination on three actual independent
physical windows. There is no assumed coupling map or deterministic
perturbation bound: the middle sample is the very Brownian path in the
white-noise integral. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem brownian_dyadic_section (F:FBM.{0} (1/2))
    (truePrice:∃K A:ℝ,0≤K ∧ 0<A ∧ SingleSectionInput (1/2) K A):
    ∃K A:ℝ,0≤K ∧ 0<A ∧
    ∀{a b q:ℝ},0<a→2*a≤b→∀(pos:0<q)(L:PathLaw (windowKernel a q))(R:PathLaw (windowKernel (q+q) b))
      (S:Set ℝ),S.Nonempty→(∀x∈S,a≤exp x ∧ exp x≤b)→∀k:ℝ→ℝ,Continuous k→(∀x∈S,0≤k x)→
      ∀{D:ℝ},0≤D→∀v:F.Ω,
      (L.μ.prod R.μ).real {z|∀t∈S,L.X t z.1+brownianPulse F (show q≤q+q by linarith) t v+R.X t z.2≤k t}*
          F.μ.real {u|blockHeight F q u≤D}
      ≤ (A*(1+(sqrt 2*blockHeight F q v+sqrt 2*D))^K)*
        ((L.μ.prod F.μ).prod R.μ).real {z|∀t∈S,L.X t z.1.1+
          brownianPulse F (show q≤q+q by linarith) t z.1.2+R.X t z.2≤k t}:=by
  obtain ⟨K,A,k0,a0,M⟩:=truePrice
  refine ⟨K,A,k0,a0,?_⟩
  intro a b q ha hab pos L R S ne range k ck hk D d0 v
  let B:=brownianWindow F pos (show q<q+q by linarith)
  let Q:=independentWindow (independentWindow L B) R
  let f:=fun z:(L.Ω×R.Ω)×F.Ω=>((z.1.1,z.2),z.1.2)
  let H:=fun u=>sqrt 2*blockHeight F q u
  have hn(w:F.Ω):0≤H w:=mul_nonneg (sqrt_nonneg _) (blockHeight_nonneg _ _ _)
  have pert(w:L.Ω×R.Ω)(z u:F.Ω)(t:ℝ)(_ht:t∈S):
      Q.X t (f (w,u))-Q.X t (f (w,z))≤(H z+H u)*exp (-(1/2:ℝ)*|t-log q|):=by
    let x:=fun h=>brownianPulse F (show q≤q+q by linarith) t h
    change (L.X t w.1+x u+R.X t w.2)-(L.X t w.1+x z+R.X t w.2)≤_
    have flip(y:F.Ω):|x y|≤H y*exp (-(1/2:ℝ)*|t-log q|):=
      (brownian_dyadic_profile F pos t y).trans
      (mul_le_mul_of_nonneg_left (profile_half _ _) (hn y))
    linarith only [flip z,flip u,le_abs_self (x u),neg_le_abs (x z)]
  have C:=M ha hab Q S ne k ck range hk (L.μ.prod R.μ) F.μ f
    (middle_rewire L.μ F.μ R.μ) H (log q) hn pert (D:=sqrt 2*D) (mul_nonneg (sqrt_nonneg _) d0) v
  have setE:{u|H u≤sqrt 2*D}={u|blockHeight F q u≤D}:=by
    ext x;exact mul_le_mul_iff_right₀ (sqrt_pos_of_pos (by norm_num : (0:ℝ)<2))
  rw [setE] at C
  exact C
#print axioms brownian_dyadic_section
end KiwiLean.R033
