import KiwiLean.R007.EndpointNoiseRotation
import KiwiLean.R007.GaussianLetterObservables
import KiwiLean.P4a.ScalarConcentration
/-! Genuine finite endpoint reserve. Every right-cut equally sees one
nondegenerate independent Gaussian scalar from a packet below those cuts.
The strip bound multiplies the remaining environment mass, which can
already be restricted by a rare survival event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R007.BlockFourier KiwiLean.P4a
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem fresh_reserve_strip {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    {f:Ω→ℝ}(fm:Measurable f){a h:ℝ}(ap:0<a)(h0:0≤h):
    (μ.prod (gaussianReal 0 1)).real {z:Ω×ℝ|abs (f z.1+a*z.2)≤h}≤(2*h/a)*μ.real univ:=by
  let D:=2*h/a
  let E:={z:Ω×ℝ|abs (f z.1+a*z.2)≤h}
  have d0:0≤D:=by dsimp only [D];positivity
  have em:MeasurableSet E:=measurableSet_le (show Measurable (fun z:Ω×ℝ=>abs (f z.1+a*z.2)) by fun_prop) measurable_const
  have sectionBound(x:Ω):
      gaussianReal 0 1 (Prod.mk x ⁻¹' E)≤ENNReal.ofReal D:=by
    rw [←ofReal_measureReal (measure_ne_top (gaussianReal 0 1) _)]
    apply ENNReal.ofReal_le_ofReal (standard_diameter d0 ?_)
    intro u hu v hv _
    change abs (f x+a*u)≤h at hu
    change abs (f x+a*v)≤h at hv
    apply (le_div_iff₀ ap).2
    nlinarith only [(abs_le.mp hu).1,(abs_le.mp hv).2]
  have F:(μ.prod (gaussianReal 0 1)) E≤ENNReal.ofReal D*μ univ:=by
    rw [Measure.prod_apply em]
    exact (lintegral_mono (g:=fun _:Ω=>ENNReal.ofReal D) sectionBound).trans_eq (lintegral_const _)
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) F).trans_eq
    (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal d0];rfl)

theorem reserve_packet_variance {d L n:ℕ}{r:ℝ}(r0:0≤r)(low:r*((d:ℝ)+1)≤L)
    (late:d<L^2)(h:ℕ→ℝ)(hp:∀i∈range n,0<h i)(h1:∀i∈range n,h i≤1):
    (n:ℝ)*(exp (-(1/2:ℝ))*r)^2 ≤
      ∑i∈range n,(cellSD (h i)*reserveGain d (L+i))^2:=by
  calc _=∑_i∈range n,(exp (-(1/2:ℝ))*r)^2:=by simp
       _≤_:=by
        apply sum_le_sum;intro i hi
        have sq:L^2≤(L+i)^2:=Nat.pow_le_pow_left (by omega) _
        rw [reserveGain,ite_eq_right (not_le.mpr (late.trans_le sq))]
        have ih: r≤((L+i:ℕ):ℝ)/((d:ℝ)+1):=by
          apply (le_div_iff₀ (by positivity)).2
          exact low.trans (by exact_mod_cast (show L≤L+i by omega))
        have sd:exp (-(1/2:ℝ))≤cellSD (h i):=
          (exp_le_exp.mpr (by linarith only [h1 i hi])).trans (cell_sandwich (hp i hi)).1
        exact pow_le_pow_left₀ (mul_nonneg (exp_pos _).le r0)
          (mul_le_mul sd ih r0 (cell_sd_positive (hp i hi)).le) _

#print axioms fresh_reserve_strip
#print axioms reserve_packet_variance
end KiwiLean.R007.Gaussian
