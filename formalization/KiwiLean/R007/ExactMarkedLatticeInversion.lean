import KiwiLean.R007.LocalInversion
import Mathlib.MeasureTheory.Integral.Prod
/-! Exact complex-valued lattice inversion for a mark of the same
sample that produces the integer charge; there is no factorization of
that mark from the charge. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open KiwiLean.R404 (latticePhase norm_latticePhase angleMeasure shellCharacteristic lattice_inversion)
open scoped ENNReal Topology

theorem angular_atom (m n:ℕ):
    (∫t,latticePhase t m*latticePhase (-t) n ∂angleMeasure) =
      if m=n then ((2*Real.pi:ℝ):ℂ) else 0:=by
  let μ:Measure ℕ:=Measure.dirac m
  have I(k:ℕ):μ.real {k}=(if m=k then 1 else 0):=by
    by_cases h:m=k
    · subst k;simp [μ,measureReal_def,Measure.dirac_apply' _ (measurableSet_singleton _)]
    · simp [μ,measureReal_def,Measure.dirac_apply' _ (measurableSet_singleton _),h]
  have S:Summable (fun k:ℕ=>|μ.real {k}|):=summable_of_ne_finset_zero (s:={m}) (by
    intro k hk;rw[I,ite_eq_right];simp;intro h;subst k;simp at hk)
  have F(t:ℝ):shellCharacteristic (fun k=>μ.real {k}) t=latticePhase t m:=by
    rw [characteristic_eq_integral];simp [μ]
  have L:=lattice_inversion S n
  simp_rw [F] at L
  have q:((2*Real.pi:ℝ):ℂ)≠0:=by exact_mod_cast (show 2*Real.pi≠0 by positivity)
  rw [←(eq_div_iff q).mp L,I];split_ifs <;> norm_num

def mixedIntegrand {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(Q:Ω→ℕ)
    (F:Ω→ℂ)(n:ℕ)(t:ℝ):ℂ:=∫z,F z*(latticePhase t (Q z)*latticePhase (-t) n) ∂μ

theorem marked_lattice_inversion {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (Q:Ω→ℕ)(F:Ω→ℂ)(n:ℕ)(qm:Measurable Q)(fm:Measurable F)(B:ℝ)(hb:∀z,‖F z‖≤B):
    (∫t,mixedIntegrand μ Q F n t ∂angleMeasure)=((2*Real.pi:ℝ):ℂ)*∫z in {w|Q w=n},F z ∂μ:=by
  let _ :IsFiniteMeasure angleMeasure:=by dsimp[angleMeasure];infer_instance
  let H:=fun (t:ℝ)(z:Ω)=>F z*(latticePhase t (Q z)*latticePhase (-t) n)
  have hm:Measurable (Function.uncurry H):=by unfold H Function.uncurry latticePhase;fun_prop
  have hb':∀v:ℝ×Ω,‖Function.uncurry H v‖≤B:=by
    rintro ⟨t,z⟩;simpa only[Function.uncurry,H,norm_mul,norm_latticePhase,mul_one] using hb z
  have I:=Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all (angleMeasure.prod μ) hb')
  let A:Set Ω:={z|Q z=n}
  have ma:MeasurableSet A:=qm (measurableSet_singleton _)
  calc (∫t,mixedIntegrand μ Q F n t ∂angleMeasure)=∫z,∫t,H t z ∂angleMeasure ∂μ:=integral_integral_swap I
       _=∫z,A.indicator (fun x=>((2*Real.pi:ℝ):ℂ)*F x) z ∂μ:=by
         apply integral_congr_ae;apply ae_of_all;intro z
         dsimp only[H];rw[integral_const_mul,angular_atom]
         by_cases h:Q z=n
         · rw [ite_eq_left h,indicator_of_mem (show z∈A from h)];exact mul_comm _ _
         · rw [ite_eq_right h,indicator_of_notMem (show z∉A from h),mul_zero]
       _=_:=by rw[integral_indicator ma,integral_const_mul]

theorem scaled_marked_inversion {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (Q:Ω→ℕ)(F:Ω→ℂ)(n:ℕ)(qm:Measurable Q)(fm:Measurable F)(B:ℝ)(hb:∀z,‖F z‖≤B){s:ℝ}(sp:0<s):
    (∫t in Ioc (-Real.pi*s) (Real.pi*s),mixedIntegrand μ Q F n (t/s))
      =((2*Real.pi*s:ℝ):ℂ)*∫z in {w|Q w=n},F z ∂μ:=by
  have hs:=marked_lattice_inversion μ Q F n qm fm B hb
  rw [angleMeasure,←intervalIntegral.integral_of_le (by linarith [Real.pi_pos]:-Real.pi≤Real.pi)] at hs
  rw [←intervalIntegral.integral_of_le (by nlinarith [mul_pos Real.pi_pos sp]:-Real.pi*s≤Real.pi*s),
    intervalIntegral.integral_comp_div _ sp.ne',mul_div_cancel_right₀ _ sp.ne',mul_div_cancel_right₀ _ sp.ne',hs,Complex.real_smul]
  push_cast;ring

#print axioms scaled_marked_inversion
end KiwiLean.R007.BlockFourier.MacroBridge
