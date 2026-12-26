import KiwiLean.R007.OrdinaryMacroFiniteReadout
import KiwiLean.R007.OrdinaryPermanentSample
/-! Anti-concentration in the actual finite raw-end experiment, *after*
keeping the original sheet under an arbitrary wall. The independent
rotated sheet is part of the sampler itself. Every macroscopic cut shares
one nondegenerate reserve coordinate, so this is not a mesh union bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

def permanentNormalCut {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}(J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    {m:ℕ}(M:ℝ)(k:ℕ)(z:PermanentSample Ω m):ℝ:=
  (@packetStep m (fun j=>1+hybridOwnCoeff m M j) (fun i=>J (logCell i) z.1.1.1) k+
   @packetStep m (hybridReserveCoeff m M) (fun i=>J (logCell i) z.1.1.2) k)/sqrt ((m:ℝ)+1)

theorem ordinary_packet_eval_meas {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(m:ℕ)(c:ℕ→ℝ)(k:ℕ):
    Measurable (fun z:Ω=>@packetStep m c (fun j=>J (logCell j) z) k):=by
  unfold packetStep
  apply Finset.measurable_fun_sum; intro b _
  apply Finset.measurable_fun_sum; intro i _
  exact measurable_const.mul (measurable_const.mul (eval_meas J _))

theorem permanent_right_minimum_strip {Ω I:Type}[MeasurableSpace Ω][Countable I]
    {P:Measure Ω}[IsProbabilityMeasure P](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (A:Set Ω){m:ℕ}(hm:0<m){a M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(a0:0<a)(a1:a≤1)
    (big:8≤a*((m:ℝ)+1))(late:4<(m:ℝ)*(a/8)^2)
    (s:Finset I)(non:s.Nonempty)(K:I→ℕ)(inRange:∀i,a*((m:ℝ)+1)≤K i)
    (b:I→ℝ){δ:ℝ}(dp:0≤δ):
    let Q:=(((P.restrict A).prod P).prod P).prod (permanentUniforms m)
    Q.real {z:PermanentSample Ω m|abs (s.inf' non (fun i=>-permanentNormalCut J M (K i) z-b i))≤δ}≤
       (2*δ/macroReserveFloor a)*P.real A:=by
  intro Q
  let L:=fun z:PermanentSample Ω m=>z.1.1
  let μ:=P.restrict A
  have lawL:MeasurePreserving L Q (μ.prod P):=measurePreserving_fst.comp measurePreserving_fst
  let N:=sqrt ((m:ℝ)+1)
  let own:=fun i z=>-@packetStep m (fun j=>1+hybridOwnCoeff m M j) (fun j=>J (logCell j) z) (K i)/N-b i
  let free:=fun i z=>@packetStep m (hybridReserveCoeff m M) (fun j=>J (logCell j) z) (K i)/N
  have o(i:I):Measurable (own i):=((ordinary_packet_eval_meas J m _ _).neg.div_const N).sub measurable_const
  have f(i:I):Measurable (free i):=(ordinary_packet_eval_meas J m _ _).div_const N
  let S:Set (Ω×Ω):={p|abs (s.inf' non (fun i=>own i p.1-free i p.2))≤δ}
  have me:MeasurableSet S:=measurableSet_le (continuous_abs.measurable.comp
      (finite_min_meas s non _ (fun i=>((o i).comp measurable_fst).sub ((f i).comp measurable_snd)))) measurable_const
  have E:{z:PermanentSample Ω m|abs (s.inf' non (fun i=>-permanentNormalCut J M (K i) z-b i))≤δ}=L ⁻¹' S:=by
    ext z;change abs (s.inf' non _ )≤δ ↔ abs (s.inf' non _)≤δ
    have H(i:I):-permanentNormalCut J M (K i) z-b i=own i z.1.1.1-free i z.1.1.2:=by
      unfold permanentNormalCut;dsimp only [own,free,N];ring
    simp_rw [H]
    rfl
  rw [E,lawL.measureReal_preimage me.nullMeasurableSet]
  have H:=genuine_negative_finite_readout_strip J law μ hm mp lim a0 a1 big late s non K inRange own o dp
  simpa only [μ,measureReal_restrict_apply_univ] using H

#print axioms permanent_right_minimum_strip
end KiwiLean.R007.Gaussian
