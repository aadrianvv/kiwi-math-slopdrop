import KiwiLean.R007.GaussianCurveVariation
import KiwiLean.R007.ActualRosenthalRows
/-! An actual all-k local control of the Gaussian variance correction.
Uniform for the complete range K≤k≤2K, for every even or odd moment,
without charging a factor of K in the square root of the probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R007.Moments KiwiLean.R007.BlockApprox
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem positive_sum_integral {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)(p:ℕ)
    (A B:Ω→ℝ)(mA:Measurable A)(mB:Measurable B)(a:∀x,0≤A x)(b:∀x,0≤B x)
    (iA:Integrable (fun x=>(A x)^p) μ)(iB:Integrable (fun x=>(B x)^p) μ):
    Integrable (fun x=>(A x+B x)^p) μ ∧
      (∫x,(A x+B x)^p ∂μ)≤(2:ℝ)^p*((∫x,(A x)^p ∂μ)+(∫x,(B x)^p ∂μ)):=by
  have E(x:Ω):(A x+B x)^p≤2^p*((A x)^p+(B x)^p):=by
    simpa only [abs_of_nonneg (a x),abs_of_nonneg (b x),abs_of_nonneg (add_nonneg (a x) (b x))] using abs_add_upper (A x) (B x) p
  have J:Integrable (fun x=>(2:ℝ)^p*((A x)^p+(B x)^p)) μ:=(iA.add iB).const_mul _
  have K:Integrable (fun x=>(A x+B x)^p) μ:=J.mono' ((mA.add mB).pow_const _).aestronglyMeasurable
    (ae_of_all _ (fun x=>by rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (a x) (b x)) p)];exact E x))
  refine ⟨K,(integral_mono K J E).trans_eq ?_⟩
  rw [integral_const_mul,integral_add iA iB]

theorem threshold_measurable {d:ℕ}(L:ℕ)(δ:ℕ→ℝ)(k:ℕ):
    Measurable (fun x:Fin d→ℝ=>thresholdCurve L δ x k):=by
  unfold thresholdCurve linearCellTotal
  exact Finset.measurable_fun_sum _ (fun (i:Fin d) _=>measurable_const.mul (measurable_pi_apply (X:=fun _:Fin d=>ℝ) i))

theorem threshold_constant_after {d:ℕ}(L:ℕ)(lp:0<L)(δ:ℕ→ℝ)(x:Fin d→ℝ)(k:ℕ)(large:L+d≤k):
    thresholdCurve L δ x k=∑i,δ i.val*x i:=by
  unfold thresholdCurve linearCellTotal
  apply sum_congr rfl;intro i _
  have p:0<((L+i.val:ℕ):ℝ):=by exact_mod_cast (show 0<L+i.val by omega)
  have f:1≤(k:ℝ)/((L+i.val:ℕ):ℝ):=(one_le_div p).mpr (by exact_mod_cast (show L+i.val≤k by omega))
  simp only [rowWeight,min_eq_left f,one_mul]

theorem dyadic_curve_envelope (d L K p:ℕ)(lp:0<L)(kp:0<K)(width:d≤L)
    (δ:ℕ→ℝ){ε:ℝ}(ep:0≤ε)(D:∀i∈range d,|δ i|≤ε):
    let Q:=normalCells (fun _=>1) d
    let r:=min 1 ((K:ℝ)/L)*ε*sqrt (d:ℝ)
    ∃E:(Fin d→ℝ)→ℝ, Measurable E ∧ (∀x,0≤E x) ∧
      (∀x,∀k, K≤k→k≤2*K→|thresholdCurve L δ x k|≤E x) ∧
      Integrable (fun x=>(E x)^p) Q ∧
        (∫x,(E x)^p ∂Q)≤(2:ℝ)^p*(1+2^p)*(r^p*normalMoment p):=by
  intro Q r
  let A:=fun x:Fin d→ℝ=>|thresholdCurve L δ x K|
  have ma:Measurable A:=by simpa only [Real.norm_eq_abs] using (threshold_measurable (d:=d) L δ K).norm
  have a(x):0≤A x:=abs_nonneg _
  have I:=curve_initial_price (d:=d) L K p lp δ ep D
  let b:=min 1 ((K:ℝ)/L)
  have bp:0≤b:=le_min zero_le_one (by positivity)
  have nn:0≤r:=mul_nonneg (mul_nonneg bp ep) (sqrt_nonneg _)
  have nm:0≤normalMoment p:=integral_nonneg (fun _=>by positivity)
  have cost:0≤r^p*normalMoment p:=mul_nonneg (pow_nonneg nn _) nm
  by_cases small:K≤2*L
  · let Δ:=fun (j:Fin K)(x:Fin d→ℝ)=>thresholdCurve L δ x (K+j.val+1)-thresholdCurve L δ x (K+j.val)
    let B:=fun x=>∑j:Fin K,|Δ j x|
    have md(j:Fin K):Measurable (Δ j):=(threshold_measurable L δ _).sub (threshold_measurable L δ _)
    have mb:Measurable B:=Finset.measurable_fun_sum _ (fun j _=>by simpa only [Real.norm_eq_abs] using (md j).norm)
    have nb(x):0≤B x:=sum_nonneg fun _ _=>abs_nonneg _
    have H:=moment_of_sum_abs kp p Δ md _ (fun j=>curve_increment_price (d:=d) L (K+j.val) p lp δ ep D)
    have hh:=positive_sum_integral Q p A B ma mb a nb I.1 H.1
    refine ⟨fun x=>A x+B x,ma.add mb,fun x=>add_nonneg (a x) (nb x),?_,hh.1,?_⟩
    · intro x k h0 h1
      have X:=maximal_finite_increment (thresholdCurve L δ x) K (k-K) K (by omega)
      rw [show K+(k-K)=k by omega,←Fin.sum_univ_eq_sum_range] at X
      exact X
    · have lpos:0<(L:ℝ):=by exact_mod_cast lp
      have ratio:(K:ℝ)/L≤2*b:=by
        dsimp only [b];rcases le_total ((K:ℝ)/L) 1 with le|ge
        · rw [min_eq_right le];nlinarith only [div_nonneg (Nat.cast_nonneg K) lpos.le]
        · rw [min_eq_left ge,mul_one];exact (div_le_iff₀ lpos).mpr (by exact_mod_cast small)
      have V:((K:ℝ)*(1/(L:ℝ)*ε*sqrt (d:ℝ)))≤2*r:=by
        calc _=((K:ℝ)/L)*ε*sqrt (d:ℝ):=by ring
             _≤(2*b)*ε*sqrt (d:ℝ):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ratio ep) (sqrt_nonneg _)
             _=2*r:=by unfold r;ring
      have G:(∫x,(B x)^p ∂Q)≤(2:ℝ)^p*(r^p*normalMoment p):=by
        apply H.2.trans;rw [←mul_assoc,←mul_pow]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) V p) nm).trans_eq (by ring)
      exact hh.2.trans ((mul_le_mul_of_nonneg_left (add_le_add I.2 G) (by positivity)).trans_eq (by ring))
  · refine ⟨A,ma,a,?_,I.1,I.2.trans ?_⟩
    · intro x k hk _
      dsimp only [A]
      have h:L+d≤K:=by omega
      rw [threshold_constant_after L lp δ x K h,threshold_constant_after L lp δ x k (h.trans hk)]
    · have V:1≤(2:ℝ)^p:=one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_left cost (one_le_mul_of_one_le_of_one_le V (by linarith))

#print axioms dyadic_curve_envelope
end KiwiLean.R007.BlockFourier
