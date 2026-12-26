import KiwiLean.S0003.FiniteOffsetUnitWitness
import KiwiLean.S0003.BallPolarFirstOrder
import KiwiLean.S0003.BallTwoCollarRead
/-! Genuine finite-offset lower on a bounded collar, sharper than the
two-ball gain for configurations at the inverse logarithmic scale. No
zero boundary value at the outer chart is required. Only the first
(inner) energy has coefficient one; the outer energy and the original
squared mass have explicit vanishing coefficients. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Set Filter Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology
variable {ι H:Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_finite_offset_two_collar (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ)
    (bp:0<β) (dim:Module.finrank ℝ H=β+2) (Y:ι→H) {B ζ δ ε L T:ℝ}
    (zn:0≤ζ) (dn:0≤δ) (shr:ζ*δ≤1/4) (off:δ*B≤1/8) (bd:∀i,‖Y i‖≤B)
    (l2:2≤L) (outer:2*L≤T) (ep:0<ε) (e1:ε≤1)
    (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D)
    (hit:∀x∈(⋃i,closedBall (δ • Y i) (1-ζ*δ)),1≤F x):
    (β:ℝ)*(1-ε)*(μ.toSphere.real univ+(β:ℝ)*δ*
      (∫e:sphere (0:H) 1,finiteAngularSupport Y e-ζ ∂μ.toSphere)-
      (β:ℝ)*(2*B^2*δ^2)*μ.toSphere.real univ) ≤
      ballDirichlet μ D 0 (2*L) +
      (8*(2:ℝ)^β/(ε*L^β))*ballDirichlet μ D 0 (2*T) +
      (2*(2:ℝ)^(β+2)*(β:ℝ)*(2:ℝ)^β/(ε*T^(β+2)))*
        (∫x in closedBall (0:H) (2*T),F x^2 ∂μ):=by
  let f:=fun e:sphere (0:H) 1=>finiteAngularSupport Y e-ζ
  let R:=fun e:sphere (0:H) 1=>1+δ*f e-2*B^2*δ^2
  have lp:0<L:=by linarith
  have tp:0<T:=by linarith
  have fc:Continuous f:=(finiteAngularSupport_continuous Y).sub continuous_const
  have rc:Continuous R:=by dsimp only [R];fun_prop
  have w (e:sphere (0:H) 1):0<R e ∧ R e≤2 ∧ R e • e.val∈(⋃i,closedBall (δ • Y i) (1-ζ*δ)):=
    finite_offset_true_witness Y dn off shr zn bd e
  have low:=actual_star_collar_tangent μ β bp (by omega) F D hd dc R f rc fc (B:=2)
    (fun e=>(w e).1) (fun e=>(w e).2.1) l2 lp ep e1 (δ:=δ) (err:=2*B^2*δ^2)
      (fun _=>le_rfl) (fun e=>hit _ (w e).2.2)
  have ex:=actual_nested_ball_mass μ β bp (by omega) F D hd dc (0:H) (by linarith:0≤2*L) outer tp
  let c:=(β:ℝ)*(2:ℝ)^β/ε/L^(β+2)
  have cpos:0≤c:=by dsimp only [c];positivity
  have cap:=low.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ex cpos))
  have bb:0<(β:ℝ):=by exact_mod_cast bp
  have eId:c*(2*(2*L)^2/(β:ℝ))=8*(2:ℝ)^β/(ε*L^β):=by
    dsimp only [c];rw [pow_add];field_simp;ring
  have mId:c*(2*(2*L)^(β+2)/T^(β+2))=2*(2:ℝ)^(β+2)*(β:ℝ)*(2:ℝ)^β/(ε*T^(β+2)):=by
    dsimp only [c];rw [mul_pow];field_simp
  dsimp only [f] at cap
  rw [←eId,←mId]
  exact cap.trans_eq (by ring)

#print axioms actual_finite_offset_two_collar
end KiwiLean.S0003
