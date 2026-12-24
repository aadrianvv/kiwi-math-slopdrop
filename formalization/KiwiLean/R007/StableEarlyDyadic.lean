import KiwiLean.R007.GaussianCellDisintegration
import KiwiLean.R007.EarlyWingCoupling
import KiwiLean.R033.GroupStitch
/-! One fixed auxiliary mesh per block gives a single coupling that
works at *every* subsequent temperature, with no limit selection:
disintegrate the exact i.i.d. exponential vector over the old rounded
counts, then round that same vector into the new geometric counts.
All other recorded variables (including the full white sheet) survive. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem lift_rounded_wing {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {d:ℕ} (h:Fin d→ℝ) (hp:∀i,0<h i) (g:Ω→Fin d→ℕ)
    (U:MeasurePreserving g P (blockLaw (fun i=>expSuccess (h i) (hp i)))):
    ∃Q:Measure (Ω×(Fin d→ℝ)),IsProbabilityMeasure Q ∧
      MeasurePreserving Prod.fst Q P ∧ MeasurePreserving Prod.snd Q (expNoise d) ∧
      (∀ᵐz ∂Q,∀i,rounded (h i) (z.2 i)=g z.1 i) ∧
      (∀(a:Fin d→ℝ)(ap:∀i,0<a i),
        MeasurePreserving (fun z i=>rounded (a i) (z.2 i)) Q (blockLaw (fun i=>expSuccess (a i) (ap i)))):=by
  let f:=fun x:Fin d→ℝ=>fun i=>rounded (h i) (x i)
  have wf:Measurable f:=Measurable.of_eval (fun i=>(measurable_rounded _).comp (measurable_pi_apply i))
  have same:P.map g=(expNoise d).map f:=U.map_eq.trans (joint_rounded_law h hp).symm
  obtain ⟨Q,hQ,F,S,E⟩:=lift_equal_observables P (expNoise d) g f U.measurable wf same
  refine ⟨Q,hQ,F,S,?_,?_⟩
  · filter_upwards [E] with z eq i;exact congrFun eq i
  · intro a ap
    have H:MeasurePreserving (fun x:Fin d→ℝ=>fun i=>rounded (a i) (x i)) (expNoise d) (blockLaw (fun i=>expSuccess (a i) (ap i))):=
      ⟨Measurable.of_eval (fun i=>(measurable_rounded _).comp (measurable_pi_apply i)),joint_rounded_law a ap⟩
    exact H.comp S

theorem stable_all_temperatures {d:ℕ} (h:Fin d→ℝ) (hp:∀i,0<h i):
    ∀ᵐx ∂expNoise d,∀(a:Fin d→ℝ)(ap:∀i,0<a i)(s:Finset (Fin d))(w:Fin d→ℝ),
    |(∑i∈s,w i*(a i*centeredGeo (expSuccess (a i) (ap i)) (rounded (a i) (x i))))-
      (∑i∈s,w i*(h i*centeredGeo (expSuccess (h i) (hp i)) (rounded (h i) (x i))))|≤
      ∑i∈s,|w i|*(a i+h i):=by
  filter_upwards [expNoise_nonnegative d] with x nx a ap s w
  rw [←sum_sub_distrib]
  calc _≤∑i∈s,|w i*(a i*centeredGeo (expSuccess (a i) (ap i)) (rounded (a i) (x i)))-
          w i*(h i*centeredGeo (expSuccess (h i) (hp i)) (rounded (h i) (x i)))|:=abs_sum_le_sum_abs _ _
       _≤_:=by
         apply sum_le_sum;intro i _
         rw [←mul_sub,abs_mul]
         apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
         exact (abs_sub_le _ (x i-1) _).trans (add_le_add (centered_round_error (ap i) (nx i))
           (by rw [abs_sub_comm];exact centered_round_error (hp i) (nx i)))

/-- For the physical block [L,2L) with seed h*=1/L, every possible
prefix/subset has at most three units of total centered rounding error
when L²≤M. This holds simultaneously for all the eligible M. -/
theorem stable_early_price (L:ℕ) (lp:0<L):
    ∀ᵐx ∂expNoise L,∀(M:ℝ)(mp:0<M)(early:(L:ℝ)^2≤M)(s:Finset (Fin L)),
    |(∑i∈s,(((L:ℝ)+i.val)/M)*centeredGeo (expSuccess (((L:ℝ)+i.val)/M) (by positivity)) (rounded (((L:ℝ)+i.val)/M) (x i)))-
      (∑i∈s,(1/(L:ℝ))*centeredGeo (expSuccess (1/(L:ℝ)) (by positivity)) (rounded (1/(L:ℝ)) (x i)))|≤3:=by
  have lp':0<(L:ℝ):=by exact_mod_cast lp
  filter_upwards [stable_all_temperatures (fun _:Fin L=>1/(L:ℝ)) (fun _=>by positivity)] with x term M mp early s
  specialize term (fun i=>((L:ℝ)+i.val)/M) (fun _=>by positivity) s (fun _=>1)
  simp only [abs_one,one_mul] at term
  refine term.trans ?_
  have h (i:Fin L):((L:ℝ)+i.val)/M≤2/(L:ℝ):=by
    apply (div_le_div_iff₀ mp lp').mpr
    have le:(i.val:ℝ)≤L:=by exact_mod_cast i.isLt.le
    nlinarith only [early,mul_le_mul_of_nonneg_right le lp'.le]
  have C:=sum_le_sum (s:=s) (fun i _=>add_le_add_left (h i) (1/(L:ℝ)))
  simp only [sum_const,nsmul_eq_mul] at C
  have cs:(s.card:ℝ)≤L:=by exact_mod_cast (show s.card≤L by simpa using s.card_le_univ)
  calc _≤_:=by simpa only [add_comm] using C
       _≤(L:ℝ)*(2/(L:ℝ)+1/(L:ℝ)):=by
          rw [add_comm (1/(L:ℝ)) (2/(L:ℝ))]
          exact mul_le_mul_of_nonneg_right cs (by positivity)
       _=3:=by field_simp [lp'.ne'];ring

#print axioms lift_rounded_wing
#print axioms stable_early_price
end KiwiLean.R007.BlockFourier
