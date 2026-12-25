import KiwiLean.R007.ExactCurtissLimit
/-! Continuity theorem for genuine two-sided real MGFs converging to a
Gaussian MGF. No exponential moments of the early measures are assumed.
In particular it applies when a small finite geometric partition has an
infinite MGF outside its physical domain. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionCurtiss
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

theorem tight_range_from_two_sides (μ:ℕ→ProbabilityMeasure ℝ){C:ℝ}
    (mom:∀n,Integrable (fun x:ℝ=>exp x) (μ n:Measure ℝ) ∧
       Integrable (fun x:ℝ=>exp (-x)) (μ n:Measure ℝ) ∧
       (∫x,exp x ∂(μ n:Measure ℝ))+(∫x,exp (-x) ∂(μ n:Measure ℝ))≤C) :
    IsTightMeasureSet (range fun n=>(μ n:Measure ℝ)):=by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε pos
  by_cases e:ε=⊤
  · subst ε;exact ⟨∅,isCompact_empty,fun _ _=>le_top⟩
  have ep:0<ε.toReal:=ENNReal.toReal_pos pos.ne' e
  let R:=1+|C|/ε.toReal
  have rp:0<R:=by dsimp[R];positivity
  refine ⟨Icc (-R) R,isCompact_Icc,?_⟩
  rintro _ ⟨n,rfl⟩
  let f:=fun x:ℝ=>exp x+exp (-x)
  have non(x:ℝ):0≤f x:=by dsimp[f];positivity
  have X(x:ℝ):|x|≤f x:=by
    rcases le_total 0 x with h|h
    · rw[abs_of_nonneg h];have B:=add_one_le_exp x;dsimp [f];linarith only[B,(exp_pos (-x))]
    · rw[abs_of_nonpos h];have B:=add_one_le_exp (-x);dsimp[f];linarith only[B,exp_pos x]
  have sub:(Icc (-R) R)ᶜ⊆{x:ℝ|R≤f x}:=by
    intro x h;have q : ¬ |x|≤R := fun z=>h (abs_le.mp z);exact (lt_of_not_ge q).le.trans (X x)
  obtain ⟨i₁,i₂,H⟩:=mom n
  have B:=mul_meas_ge_le_integral_of_nonneg (μ:=(μ n:Measure ℝ)) (ae_of_all _ non) (i₁.add i₂) R
  change R*Measure.real (μ n:Measure ℝ) {x|R≤f x}≤∫x,f x ∂(μ n:Measure ℝ) at B
  have U:R*(μ n:Measure ℝ).real (Icc (-R) R)ᶜ≤C:=calc
    _ ≤ R*(μ n:Measure ℝ).real {x|R≤f x}:=mul_le_mul_of_nonneg_left (measureReal_mono sub) rp.le
    _ ≤ ∫x,f x ∂(μ n:Measure ℝ):=B
    _ ≤ C:=by dsimp[f];rw[integral_add i₁ i₂];exact H
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) e).mp
  change (μ n:Measure ℝ).real (Icc (-R) R)ᶜ≤ε.toReal
  apply le_of_mul_le_mul_left _ rp
  apply U.trans
  have E:R*ε.toReal=ε.toReal+|C|:=by dsimp[R];field_simp [ep.ne']
  rw[E];linarith only[le_abs_self C,ep]

theorem tendsto_gaussian_of_mgf (μ:ℕ→ProbabilityMeasure ℝ) (m:ℝ) (s:ℝ≥0)
    (conv:∀t:ℝ,Tendsto (fun n=>mgf id (μ n:Measure ℝ) t) atTop (𝓝 (exp (m*t+(s:ℝ)*t^2/2)))):
    Tendsto μ atTop (𝓝 (⟨gaussianReal m s,inferInstance⟩:ProbabilityMeasure ℝ)):=by
  let G:=fun t:ℝ=>exp (m*t+(s:ℝ)*t^2/2)
  have P(t:ℝ):0<G t:=exp_pos _
  have B(t:ℝ):∀ᶠ n in atTop,Integrable (fun x:ℝ=>exp (t*x)) (μ n:Measure ℝ) ∧ mgf id (μ n:Measure ℝ) t≤G t+1:=by
    filter_upwards [(conv t).eventually_const_lt (P t),(conv t).eventually_lt_const (show G t<G t+1 by linarith)] with n lo hi
    exact ⟨mgf_pos_iff.mp lo,hi.le⟩
  obtain ⟨N,hN⟩:=eventually_atTop.mp ((B 1).and (B (-1)))
  let v:=fun n=>μ (n+N)
  have bound : IsTightMeasureSet (range fun n=>(v n:Measure ℝ)):=by
    apply tight_range_from_two_sides (C:=G 1+1+(G (-1)+1))
    intro n
    obtain ⟨⟨i₁,b₁⟩,⟨i₂,b₂⟩⟩:=hN (n+N) (Nat.le_add_left _ _)
    refine ⟨by simpa [one_mul,v] using i₁,by simpa [neg_one_mul,v] using i₂,?_⟩
    simpa [mgf,v] using add_le_add b₁ b₂
  have K:IsCompact (closure (range v)):=isCompact_closure_of_isTightMeasureSet (bound.subset (by
    rintro _ ⟨ν,⟨n,rfl⟩,rfl⟩;exact ⟨n,rfl⟩))
  apply (tendsto_add_atTop_iff_nat N).mp
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨ν,_,sub,hsub,L⟩:=K.isSeqCompact (fun n=>subset_closure (mem_range_self (ns n)))
  have ix:Tendsto (fun n=>ns (sub n)+N) atTop atTop :=(tendsto_add_atTop_nat N).comp (hn.comp hsub.tendsto_atTop)
  have E:(ν:Measure ℝ)=gaussianReal m s:=by
    apply measure_eq_gaussian_of_mgf
    intro t
    have J : ∀ᶠ i in atTop,Integrable (fun x:ℝ=>exp (t*x)) (μ i:Measure ℝ) ∧
        Integrable (fun x:ℝ=>exp ((2*t)*x)) (μ i:Measure ℝ) ∧ mgf id (μ i:Measure ℝ) (2*t)≤G (2*t)+1 :=
      ((B t).and (B (2*t))).mono (fun _ z=>⟨z.1.1,z.2.1,z.2.2⟩)
    exact (weak_MGF_limit (B:=G (2*t)+1) L ((conv t).comp ix) (ix.eventually J)).2
  exact ⟨sub,by simpa only[show ν=(⟨gaussianReal m s,inferInstance⟩:ProbabilityMeasure ℝ) from Subtype.ext E,v,Function.comp_def] using L⟩

#print axioms tight_range_from_two_sides
#print axioms tendsto_gaussian_of_mgf
end KiwiLean.R007.PartitionCurtiss
