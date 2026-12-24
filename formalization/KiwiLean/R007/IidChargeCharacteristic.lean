import KiwiLean.R007.ShiftedGaussian
/-! An iid pair of integer wings has a squared Fourier transform.
Its absolute Fourier tails are no greater than those of either wing,
but its centered characteristic profile has double variance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter
open scoped ENNReal Topology
open KiwiLean.R404 (latticePhase norm_latticePhase)

def doubleChargeLaw (μ:Measure ℕ):Measure ℕ:=(μ.prod μ).map (fun q:ℕ×ℕ=>q.1+q.2)
instance (μ:Measure ℕ)[IsProbabilityMeasure μ]:IsProbabilityMeasure (doubleChargeLaw μ):=
  by unfold doubleChargeLaw;infer_instance
theorem char_double (μ:Measure ℕ)[IsProbabilityMeasure μ] (θ:ℝ):
    (∫k,latticePhase θ k ∂doubleChargeLaw μ)=(∫k,latticePhase θ k ∂μ)^2:=by
  have m:Measurable (fun q:ℕ×ℕ=>q.1+q.2):=by fun_prop
  rw [doubleChargeLaw,integral_map m.aemeasurable (measurable_of_countable (latticePhase θ)).aestronglyMeasurable]
  have add (a b:ℕ):latticePhase θ (a+b)=latticePhase θ a*latticePhase θ b:=by
    unfold latticePhase;rw [←Complex.exp_add];push_cast;congr 1;ring
  simp_rw [add]
  rw [integral_prod_mul,sq]
theorem double_atom_modulus (μ:Measure ℕ) [IsProbabilityMeasure μ] (n:ℕ)(θ:ℝ):
    ‖atomIntegrand (doubleChargeLaw μ) n θ‖ ≤ ‖atomIntegrand μ n θ‖:=by
  have B:‖∫k,latticePhase θ k ∂μ‖≤1:=(norm_integral_le_integral_norm _).trans (by simp)
  rw [atomIntegrand_norm,atomIntegrand_norm,char_double,sq,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg (∫k,latticePhase θ k ∂μ)) B

theorem double_atom_centered {d:ℕ} (b n:ℕ) (p:Fin d→unitInterval) (t s:ℝ):
    atomIntegrand (doubleChargeLaw (chargeLaw b p)) n (t/s)=
      phase (t*((2*chargeMean b p-(n:ℝ))/s)) *
        (∫ x,phase (t*centeredStatistic p (fun i=>((b:ℝ)+i.val)/s) x) ∂blockLaw p)^2:=by
  have split:atomIntegrand (doubleChargeLaw (chargeLaw b p)) n (t/s)=
      atomIntegrand (chargeLaw b p) n (t/s)*atomIntegrand (chargeLaw b p) 0 (t/s):=by
    simp only [atomIntegrand,char_double,sq]
    rw [show latticePhase (-(t/s)) 0=1 by simp [latticePhase]]
    ring
  rw [split,atom_centered,atom_centered]
  rw [Nat.cast_zero,sub_zero,sq]
  have e:t*((2*chargeMean b p-(n:ℝ))/s)=
      t*((chargeMean b p-(n:ℝ))/s)+t*(chargeMean b p/s):=by ring
  rw [e,show ∀a b:ℝ,phase (a+b)=phase a*phase b from fun a b=>by simp [phase,add_mul,Complex.exp_add]]
  ring

theorem iid_shifted_profile {d:ℕ→ℕ}(b n:ℕ→ℕ)(p:∀k,Fin (d k)→unitInterval)(s:ℕ→ℝ)
    {ξ:ℝ}(hd:Tendsto (fun k=>(2*chargeMean (b k) (p k)-(n k:ℝ))/s k) atTop (𝓝 ξ))
    (hc:∀t,Tendsto (fun k=>∫x,phase (t*centeredStatistic (p k)
      (fun i=>((b k:ℝ)+i.val)/s k) x) ∂blockLaw (p k)) atTop (𝓝 (Real.exp (-(t^2/2)):ℂ))) (t:ℝ):
    Tendsto (fun k=>(atomIntegrand (doubleChargeLaw (chargeLaw (b k) (p k))) (n k) (t/s k)).re) atTop
      (𝓝 (shiftedProfile (ξ/Real.sqrt 2) (Real.sqrt 2*t))):=by
  simp_rw [double_atom_centered]
  have C:Continuous phase:=by unfold phase;fun_prop
  have T:=C.continuousAt.tendsto.comp (hd.const_mul t)
  have Z:=Complex.continuous_re.continuousAt.tendsto.comp (T.mul ((hc t).pow 2))
  have A:ξ/Real.sqrt 2*(Real.sqrt 2*t)=t*ξ:=by field_simp [(by positivity:Real.sqrt 2≠0)]
  have R:(Real.exp (-(t^2/2)):ℂ)^2=(Real.exp (-((Real.sqrt 2*t)^2/2)):ℂ):=by
    rw [←Complex.ofReal_pow,sq (Real.exp _),←Real.exp_add]
    rw [mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
    congr 2;ring
  simpa only [shiftedProfile,Function.comp_def,A,R] using Z

#print axioms double_atom_modulus
#print axioms iid_shifted_profile
end KiwiLean.R007.BlockFourier
