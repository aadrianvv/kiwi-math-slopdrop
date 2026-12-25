import KiwiLean.R007.ActualSoftCapLimit
/-! Equation (3), directly for actual finite-interval probabilities:
a strictly positive limiting ratio to hard survival, bounded below by
one and bounded above polynomially in the wall amplitude. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem actual_soft_to_hard {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {η:ℝ}(eta:0<η):
    ∃ B α:ℝ,0<B ∧ ∀D:ℝ,0≤D→∃c:ℝ,1≤c ∧ c≤B*(1+D)^α ∧
      Tendsto (fun T=>softMass P J T D η/P.real {w|∀q:ℚ,J (interior T (grid T q)) w≤0})
        atTop (𝓝 c):=by
  obtain ⟨θ,C,_,Cpos,hard,full⟩:=actual_soft_prefactors law
  obtain ⟨B,α,bp,_,K⟩:=finite_soft_polynomial law eta
  refine ⟨B,α,bp,?_⟩
  intro D d0
  obtain ⟨c,_,soft⟩:=full D η d0 eta
  let H:=fun T:ℝ=>P.real {w|∀q:ℚ,J (interior T (grid T q)) w≤0}
  have ratio:Tendsto (fun T=>softMass P J T D η/H T) atTop (𝓝 (c/C)):=by
    apply (soft.div hard Cpos.ne').congr
    intro T
    change exp (θ*T)*softMass P J T D η/(exp (θ*T)*H T)=softMass P J T D η/H T
    exact mul_div_mul_left _ _ (exp_ne_zero (θ*T))
  have nonzero:∀ᶠ T in atTop,0<H T:=by
    filter_upwards [hard.eventually (lt_mem_nhds Cpos)] with T ht
    change 0<exp (θ*T)*H T at ht
    exact pos_of_mul_pos_right ht (exp_pos (θ*T)).le
  have bounds:∀ᶠ T in atTop,1≤softMass P J T D η/H T ∧
      softMass P J T D η/H T≤B*(1+D)^α:=by
    filter_upwards [eventually_ge_atTop (1:ℝ),nonzero] with T T1 hp
    constructor
    · apply (one_le_div hp).mpr
      exact measureReal_mono (fun w hw q=>(hw q).trans (mul_nonneg d0 (exp_pos _).le)) (measure_ne_top P _)
    · apply (div_le_iff₀ hp).mpr
      simpa only [softMass,softProfile,H,zero_add] using K T1 d0 (grid T) (fun _=>0)
        (grid_mem (zero_le_one.trans T1)) (fun _=>le_rfl)
  exact ⟨c/C,ge_of_tendsto ratio (bounds.mono fun _ h=>h.1),
    le_of_tendsto ratio (bounds.mono fun _ h=>h.2),ratio⟩
#print axioms actual_soft_to_hard
end KiwiLean.R007.Gaussian
