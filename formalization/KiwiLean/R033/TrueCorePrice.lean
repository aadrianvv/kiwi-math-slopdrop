import KiwiLean.R033.TwoTailPrice
import KiwiLean.R033.WindowRestore
/-! Restoring a (possibly clipped) logarithmic core and paying for two
bounded, exponentially decaying residual tails uses a constant independent
of both the amplitude and the total duration. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal
theorem true_core_comparison (L:PathLaw stationary):∃M:ℝ,0<M ∧ ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b))
    (S:Set ℝ),S.Nonempty→∀(k:ℝ→ℝ),Continuous k→(∀x∈S,a≤exp x∧exp x≤b)→(∀x∈S,0≤k x)→
    ∀(u T l r:ℝ),0≤T→∀(f:ℝ→ℝ),(∀t∈S,t∉Icc u (u+T)→ f t≤residualTail l t+residualTail r t)→
    Q.μ.real (below Q.X S (fun t=> k t+f t))*survival L.samples L.μ T ≤ M*Q.μ.real (below Q.X S k):=by
  obtain ⟨M,mp,price⟩:=two_tail_price
  refine ⟨M,mp,?_⟩
  intro a b ha hab Q S ne k ck band hk u T l r ht f outside
  let h:=fun t=>k t+residualTail l t+residualTail r t
  have ch:Continuous h:=(ck.add (continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const).abs))).add (continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const).abs))
  have hn:∀t∈S,0≤h t:=fun t ht=>add_nonneg (add_nonneg (hk t ht) (exp_pos _).le) (exp_pos _).le
  have inc:below Q.X S (fun t=>k t+f t) ⊆ below Q.X (S\Icc u (u+T)) h:=by
    intro w hw t ht
    apply (hw _ ht.1).trans
    dsimp only [h]
    linarith only [outside t ht.1 ht.2]
  exact ((mul_le_mul_of_nonneg_right (measureReal_mono inc) measureReal_nonneg).trans
    (window_restore L ha.le (by linarith only [ha,hab]) Q S u T ht ch hn)).trans (price ha hab Q S ne k ck band hk l r)
#print axioms true_core_comparison
end KiwiLean.R033
