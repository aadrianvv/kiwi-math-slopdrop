import KiwiLean.R007.UnitBridgeGuard
import KiwiLean.P4a.IsonormalProcess
/-! An actual isonormal Hilbert bridge with a unit-Lipschitz loading
has a continuous version with all-order uniform excursion bills. The scale
is canonical variance, so singular and zero-variance cells are included. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Dyadic KiwiLean.P4a.Isonormal
open scoped ENNReal NNReal Topology

theorem white_unit_excursion {Ω E:Type} [MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    [NormedAddCommGroup E][InnerProductSpace ℝ E] (J:E→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (f:ℝ→E)(lip:∀s t,‖f s-f t‖≤abs (s-t))(h0:f 0=0)(h1:f 1=0):
    ∃ B:ℝ→Ω→ℝ,(∀t,Measurable (B t)) ∧ (∀w,Continuous (fun t=>B t w)) ∧
      (∀t,⇑(J (f t))=ᵐ[P] B t) ∧ ∀b:ℝ,∀q:ℕ,0<b→b<1→b^2=(2:ℝ)^(-(1:ℝ))→2*b^q<1→∀c:ℝ,0<c→
        P.real {w|∃t∈Icc (0:ℝ) 1,c/(1-b)<abs (B t w)}≤ (3*KiwiLean.P4b.Dyadic.moment q/(1-2*b^q))/c^q:=by
  let X:=fun t:ℝ=>⇑(J (f t))
  have V (s t:ℝ): Var[fun w=>X s w-X t w;P]≤|s-t|^((2:ℝ)*1):=by
    have eq:⇑(J (f s-f t))=ᵐ[P] fun w=>X s w-X t w:=by rw [map_sub];exact Lp.coeFn_sub _ _
    rw [←variance_congr eq,(law _).variance_eq,variance_id_gaussianReal]
    rw [NNReal.coe_pow,coe_nnnorm]
    simpa only [mul_one,Real.rpow_two] using (pow_le_pow_left₀ (norm_nonneg _) (lip s t) 2)
  have G:=eval_process law f
  have E(t:ℝ): (∫w,X t w ∂P)=0:=eval_mean law _
  obtain ⟨B,mB,hB,fB⟩:=fbm_continuous (X:=X) (h:=1) zero_lt_one (fun t=>eval_meas J _) G E V
  have VB(s t:ℝ):Var[fun w=>B s w-B t w;P]≤|s-t|^((2:ℝ)*1):=
    (variance_congr ((fB s).sub (fB t))).symm.trans_le (V s t)
  have zero(t:ℝ)(ht:f t=0):B t=ᵐ[P] fun _=>0:=by
    refine (fB t).symm.trans ?_
    change ⇑(J (f t))=ᵐ[P] fun _=>0
    rw [ht,map_zero];exact Lp.coeFn_zero ℝ 2 P
  exact ⟨B,mB,hB,fB,unit_bridge_guard_uniform hB (G.congr fB)
    (fun t=>(integral_congr_ae (fB t)).symm.trans (E t)) VB (zero 0 h0) (zero 1 h1)⟩
#print axioms white_unit_excursion
end KiwiLean.R007.BlockApprox
