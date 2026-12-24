import KiwiLean.R033.HeightPolynomial
/-! Uniform, all-order moments for the original Brownian block density.
No independence between that height and the coefficient error is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem height_major_power (c h:ℝ)(c0:0≤c)(h0:0≤h)(m j:ℕ):
    (heightMajor c m h)^j≤(2*c)^j*(1+h^(m*j)):=by
  by_cases le:h^m≤1
  · have x:heightMajor c m h≤2*c:=by unfold heightMajor;nlinarith only [mul_nonneg c0 (sub_nonneg.mpr le)]
    exact (pow_le_pow_left₀ (show 0≤heightMajor c m h from by unfold heightMajor;positivity) x j).trans
      (le_mul_of_one_le_right (pow_nonneg (by positivity) _) (by linarith only [pow_nonneg h0 (m*j)]))
  · have one:1≤h^m:=le_of_not_ge le
    have x:heightMajor c m h≤(2*c)*(h^m):=by unfold heightMajor;nlinarith only [mul_nonneg c0 (sub_nonneg.mpr one)]
    have lo:0≤heightMajor c m h:=by unfold heightMajor;positivity
    calc _ ≤ ((2*c)*(h^m))^j:=pow_le_pow_left₀ lo x j
         _ = (2*c)^j*(h^(m*j)):=by rw [mul_pow,pow_mul]
         _ ≤ _:=mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by positivity) _)

theorem all_physical_height_moments (F:FBM (1/2)){c:ℝ}(c0:0≤c)(m j:ℕ):
    ∃C:ℝ,0<C ∧ ∀q:ℝ,0<q→Integrable (fun z=>(heightMajor c m (blockHeight F q z))^j) F.μ ∧
    (∫z,(heightMajor c m (blockHeight F q z))^j ∂F.μ)≤C:=by
  let k:=m*j
  let b:=(2*c)^j
  let M:=∫w,‖F.block 1 w‖^k ∂F.μ
  have b0:0≤b:=by dsimp only [b];positivity
  have m0:0≤M:=integral_nonneg (fun _=>by positivity)
  refine ⟨1+b*(1+M),by positivity,?_⟩
  intro q pos
  let h:=blockHeight F q
  obtain ⟨I,exactI⟩:=blockHeight_moment F pos k
  have w0(z):0≤heightMajor c m (h z):=mul_nonneg c0 (by linarith only [pow_nonneg (blockHeight_nonneg F q z) m])
  have wm:Measurable (fun z=>heightMajor c m (h z)):=
    measurable_const.mul (measurable_const.add ((blockHeight_meas F q).pow_const m))
  let major:=fun z=>b*(1+h z^k)
  have J:Integrable major F.μ:=((integrable_const 1).add I).const_mul b
  have dom(z): (heightMajor c m (h z))^j≤major z:=height_major_power c (h z) c0 (blockHeight_nonneg F q z) m j
  have H:Integrable (fun z=>(heightMajor c m (h z))^j) F.μ:=
    J.mono' (wm.pow_const j).aestronglyMeasurable (ae_of_all _ (fun z=>by
       rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (w0 z) j)];exact dom z))
  refine ⟨H,(integral_mono H J dom).trans ?_⟩
  change (∫z,b*(1+blockHeight F q z^k) ∂F.μ)≤_
  rw [integral_const_mul,integral_add (integrable_const 1) I,integral_const,exactI]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  dsimp only [M];linarith
#print axioms all_physical_height_moments
end KiwiLean.R033