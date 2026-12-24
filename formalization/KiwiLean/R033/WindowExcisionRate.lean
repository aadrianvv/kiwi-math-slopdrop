import KiwiLean.R033.SechRate
import KiwiLean.R033.WindowExcision
import KiwiLean.P4b.PersistenceRate
/-! An actual length-uniform exponential estimate for deleting an entire
Kac reference block. The correction epsilon is arbitrary; no persistence
prefactor theorem, endpoint likelihood, or Girsanov bound is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
theorem stationary_uniform_lower {p:ℝ→ℝ} {β:ℝ} (hb:0≤β)
    (pos:∀t,0≤t→0<p t) (one:∀t,p t≤1) (anti:Antitone p)
    (rate:Tendsto (fun t=>-log (p t)/t) atTop (𝓝 β)) {ε:ℝ} (he:0<ε):
    ∃C:ℝ,0<C ∧ ∀t:ℝ,0≤t→C*exp (-(β+ε)*t)≤p t:=by
  obtain ⟨k,hk⟩:=eventually_atTop.1 (rate.eventually_lt_const (show β<β+ε by linarith))
  let T:=max k 1
  have t1:1≤T:=le_max_right _ _
  have kt:k≤T:=le_max_left _ _
  have tp:0<T:=lt_of_lt_of_le zero_lt_one t1
  refine ⟨p T,pos T tp.le,?_⟩
  intro t ht
  by_cases small:t≤T
  · have H:exp (-(β+ε)*t)≤1:=exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg hb he.le)) ht)
    exact (mul_le_of_le_one_right (pos T tp.le).le H).trans (anti small)
  · have hT:T<t:=lt_of_not_ge small
    have H:=hk t (kt.trans hT.le)
    have ts:0<t:=tp.trans hT
    have el:-(β+ε)*t≤log (p t):=by linarith only [(div_lt_iff₀ ts).mp H]
    exact (mul_le_of_le_one_left (exp_pos _).le (one T)).trans ((exp_le_exp.mpr el).trans_eq (exp_log (pos t ht)))

theorem kac_window_excision_rate (L:PathLaw stationary):
    ∃β:ℝ,0≤β ∧ HasRate L.samples L.μ β ∧ ∀ε:ℝ,0<ε→∃C:ℝ,0<C ∧
      ∀{a b:ℝ},0≤a→a<b→∀(Q:PathLaw (windowKernel a b)) (u T:ℝ),0≤T→
      ∀(outside:Set ℝ),outside.Nonempty→∀{k c:ℝ→ℝ},Continuous k→(∀t∈Icc u (u+T),0≤c t)→
        Q.μ.real (below Q.X outside k)*(C*exp (-(β+ε)*T)) ≤
          Q.μ.real (below Q.X outside k∩below Q.X (Icc u (u+T)) c):=by
  obtain ⟨β,hb,hr⟩:=sech_rate_exists L
  have pos:=fun t ht=>sech_survival_pos L (T:=t) ht
  have anti:Antitone (survival L.samples L.μ):=fun s t h=>measureReal_mono (fun _ hw u hu=>hw u ⟨hu.1,hu.2.trans h⟩)
  refine ⟨β,hb,⟨(eventually_ge_atTop (0:ℝ)).mono pos,hr⟩,?_⟩
  intro ε he
  obtain ⟨C,hC,H⟩:=stationary_uniform_lower hb pos (fun _=>measureReal_le_one) anti hr he
  refine ⟨C,hC,?_⟩
  intro a b ha hab Q u T ht s ne k c ck hc
  exact (mul_le_mul_of_nonneg_left (H T ht) measureReal_nonneg).trans (kac_window_excision L ha hab Q u ht s ne ck hc)
#print axioms kac_window_excision_rate
end KiwiLean.R033

