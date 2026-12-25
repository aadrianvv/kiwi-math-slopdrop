import KiwiLean.R007.ExactConditionalTwoStep
import KiwiLean.R007.ExactLatticeWeakPair

/-! A true local limit for the original lattice size even after
the full rare sign condition: with no aperiodicity assumption, the
two adjacent atoms together converge to twice the ordinary limiting
area density. This is stronger than just a tilted central limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

theorem conditional_area_paired_local_limit (M:ℕ→ℝ)(d r:ℕ→ℕ)(p:∀n,0<M n)(large:Tendsto M atTop atTop)
    {b:ℝ}(bp:0<b)(geom:Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b))
    {x:ℝ}(center:Tendsto (fun n=>((r n:ℝ)-typicalArea (d n) (-1/M n))/(M n*sqrt (M n))) atTop (𝓝 x)):
    Tendsto (fun n=>(M n*sqrt (M n))*
       ((sizeGivenCutsLaw (p n) (d n):Measure ℕ).real {r n}+
        (sizeGivenCutsLaw (p n) (d n):Measure ℕ).real {r n+1})) atTop
      (𝓝 (2*gaussianPDFReal 0 ⟨2*clock b,mul_nonneg (by norm_num) (clock_positive bp).le⟩ x)):=by
  classical
  let s:=fun n=>M n*sqrt (M n)
  let P:=fun n=>sizeGivenCutsLaw (p n) (d n)
  let u:=fun n (j:ℕ)=>|(P n:Measure ℕ).real {j+2}-(P n:Measure ℕ).real {j}|
  have sp(n:ℕ):0<s n:=mul_pos (p n) (sqrt_pos.2 (p n))
  have hi:Tendsto s atTop atTop:=large.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp large)
  obtain ⟨C,cp,ev⟩:=posterior_scale_gradient M d p large bp geom
  let B:=fun n=>∀j:ℕ,(s n)^2*u n j ≤ C
  have E:∀ᶠ n in atTop,B n:=ev
  let G:=fun n=>if B n then C/(s n)^2 else 1
  have gp(n:ℕ):0≤G n:=by by_cases H:B n <;> simp only [G, H,ite_true,ite_false] <;> positivity
  have grad(n j:ℕ):u n j≤G n:=by
    by_cases H:B n
    · rw [show G n=C/(s n)^2 from ite_eq_left H,le_div_iff₀ (sq_pos_of_pos (sp n))]
      simpa only[mul_comm] using H j
    · rw [show G n=1 from ite_eq_right H]
      change |(P n:Measure ℕ).real {j+2}-(P n:Measure ℕ).real {j}|≤(1:ℝ)
      rw[abs_le]
      constructor <;> linarith only [measureReal_le_one (μ:=(P n:Measure ℕ)) (s:={j+2}),
        measureReal_le_one (μ:=(P n:Measure ℕ)) (s:={j}),measureReal_nonneg (μ:=(P n:Measure ℕ)) (s:={j+2}),
        measureReal_nonneg (μ:=(P n:Measure ℕ)) (s:={j})]
  have bd:∀ᶠ n in atTop,(s n)^2*G n≤C:=by
    filter_upwards [E] with n hn
    rw [show G n=C/(s n)^2 from ite_eq_left hn]
    exact le_of_eq (by field_simp [(sp n).ne'])
  exact PartitionSmooth.Gaussian_pair_local_limit P r s (fun n=>typicalArea (d n) (-1/M n))
      sp hi (fun n=>areaGivenCutsLaw (p n) (d n)) (fun n=>size_posterior_push (p n) (d n)) 0
      ⟨2*clock b,mul_nonneg (by norm_num) (clock_positive bp).le⟩
      (by intro e; exact (mul_pos (by norm_num:0<(2:ℝ)) (clock_positive bp)).ne' (congrArg (fun z:ℝ≥0=>(z:ℝ)) e))
      (conditional_area_clt M d p large bp geom) center cp.le G gp grad bd

#print axioms conditional_area_paired_local_limit
end KiwiLean.R007.BlockFourier.Temperature

