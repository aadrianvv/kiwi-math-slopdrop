import KiwiLean.R033.TrueCorePrice
/-! Restoring an arbitrary deleted part of a physical window costs the
actual stationary persistence rate per unit length, even when the baseline
event is rare. Two residual tails of unit amplitude cost one factor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology
theorem core_rate_price (L:PathLaw stationary):∃β:ℝ,0≤β ∧ HasRate L.samples L.μ β ∧
  ∀ ε:ℝ,0<ε→∃C:ℝ,0<C ∧ ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b))
    (S:Set ℝ),S.Nonempty→∀(k:ℝ→ℝ),Continuous k→(∀x∈S,a≤exp x ∧ exp x≤b)→(∀x∈S,0≤k x)→
    ∀(u T l r:ℝ),0≤T→∀(f:ℝ→ℝ),(∀t∈S,t∉Icc u (u+T)→ f t≤residualTail l t+residualTail r t)→
    Q.μ.real (below Q.X S (fun t=> k t+f t)) ≤ (C*exp ((β+ε)*T))*Q.μ.real (below Q.X S k):=by
  obtain ⟨β,hβ,lim⟩:=sech_rate_exists L
  have pos:=fun t ht=>sech_survival_pos L (T:=t) ht
  have anti:Antitone (survival L.samples L.μ):=fun _ _ h=>measureReal_mono (fun _ hw u hu=>hw u ⟨hu.1,hu.2.trans h⟩)
  refine ⟨β,hβ,⟨(eventually_ge_atTop (0:ℝ)).mono pos,lim⟩,?_⟩
  intro ε he
  obtain ⟨c,hc,F⟩:=stationary_uniform_lower hβ pos (fun _=>measureReal_le_one) anti lim he
  obtain ⟨M,mp,J⟩:=true_core_comparison L
  refine ⟨M/c,div_pos mp hc,?_⟩
  intro a b ha hab Q S ne k ck band hk u T l r ht f out
  have Lw:=mul_le_mul_of_nonneg_left (F T ht) (show 0≤ Q.μ.real (below Q.X S (fun t=>k t+f t)) from measureReal_nonneg)
  have both:=Lw.trans (J ha hab Q S ne k ck band hk u T l r ht f out)
  apply ((le_div_iff₀ (mul_pos hc (exp_pos _))).mpr both).trans_eq
  rw [show -(β+ε)*T= -((β+ε)*T) by ring,exp_neg]
  field_simp
#print axioms core_rate_price
end KiwiLean.R033
