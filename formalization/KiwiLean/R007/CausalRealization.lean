import KiwiLean.R007.StandardPulse
import KiwiLean.P4a.CausalMarkov

/-! A true stationary, deterministic-time Markov state supporting the
Durfee covariance. The filtration is the whole past; the innovations
are not declared to be independent by a model axiom. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4a
open scoped RealInnerProductSpace

def coordPulse (i:Fin 2) (n:ℕ) : ℝ→ℝ := if n=0 then pulse i else fun _=>0

theorem physical_cross (i j:Fin 2) (t:ℝ):
    CrossKernel (coordPulse i) (coordPulse j) t (propagator t i j) := by
  apply CrossKernel.single 0
  · simpa only [coordPulse,ite_true] using pair_propagator i j t
  · intro n hn
    simp only [coordPulse,hn,ite_false]
    exact Pairing.left_zero _

def hidden (i:Fin 2) : Causal where
  pulse:=coordPulse i
  meas n:=by by_cases h:n=0 <;> simp only [coordPulse,h,ite_true,ite_false]; exact (pulse_cont i).measurable; exact measurable_const
  finite:=⟨_,physical_cross i i 0⟩

theorem hidden_corr (s:ℝ) {t:ℝ} (ht:0≤t) (i j:Fin 2):
    ⟪(hidden i).load (s+t),(hidden j).load s⟫=propagator t i j :=
  Causal.inner_load ht s (physical_cross _ _ _)

theorem hidden_position (s t:ℝ) :
    ⟪(hidden 0).load s,(hidden 0).load t⟫=covariance (t-s) := by
  wlog h:s≤t generalizing s t
  · rw [real_inner_comm,this t s (le_of_not_ge h),←covariance_neg,neg_sub]
  rw [real_inner_comm,show t=s+(t-s) by ring,hidden_corr s (sub_nonneg.mpr h)]
  simp [propagator,covariance,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem cut_state (s:ℝ) {t:ℝ} (ht:0≤t) (i:Fin 2) :
    cut s ((hidden i).load (s+t)) =
      (propagator t i 0) • (hidden 0).load s + (propagator t i 1) • (hidden 1).load s := by
  apply lp.ext
  funext n
  simp only [lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply]
  apply Lp.ext
  let A:=((hidden 0).load s) n
  let B:=((hidden 1).load s) n
  let a:=propagator t i 0
  let b:=propagator t i 1
  filter_upwards [cut_ae s ((hidden i).load (s+t)) n,(hidden i).coord_ae (s+t) n,
    (hidden 0).coord_ae s n,(hidden 1).coord_ae s n,Lp.coeFn_smul a A,
    Lp.coeFn_smul b B,Lp.coeFn_add (a • A) (b • B)] with x k v y z m l j
  change cut s ((hidden i).load (s+t)) n x=(a • A+b • B) x
  rw [j,k]
  change ((Iio s).indicator _ x)=(a • A) x+(b • B) x
  rw [m,l]
  change ((Iio s).indicator _ x)=a*((hidden 0).coord s n x)+b*((hidden 1).coord s n x)
  rw [y,z]
  by_cases hx:x<s
  · rw [indicator_of_mem (show x∈Iio s from hx)]
    change (hidden i).coord (s+t) n x=_
    rw [v]
    have h1:s-x∈Ioi 0:=sub_pos.mpr hx
    have h2:s+t-x∈Ioi 0:=by change 0<s+t-x;linarith
    simp only [past,indicator_of_mem h1,indicator_of_mem h2,hidden]
    rw [show s+t-x=(s-x)+t by ring]
    by_cases hn:n=0
    · simp [coordPulse,hn,pulse_shift,a,b]
    · simp [coordPulse,hn]
  · have h1 : s-x∉Ioi 0:=not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hx))
    simp [show x∉Iio s from hx,past,h1]

variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} (J:KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P))
theorem actual_predicts : Predicts J hidden (hidden 0) := by
  intro s t ht i
  let j:=i.elim 0 id
  have e : i.elim (hidden 0) hidden=hidden j:=by cases i <;> rfl
  rw [e,cut_state s ht]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (readable_state J hidden s 0))
    (Submodule.smul_mem _ _ (readable_state J hidden s 1))

theorem actual_markov_state (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    MarkovState (state J hidden) P ∧ StationaryState (state J hidden) P :=
  ⟨(actual_predicts J).markov law,state_stationary law hidden⟩

#print axioms hidden_corr
#print axioms hidden_position
#print axioms cut_state
#print axioms actual_markov_state
end KiwiLean.R007.Gaussian
