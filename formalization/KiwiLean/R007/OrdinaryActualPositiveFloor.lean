import KiwiLean.R007.OriginalGridProbability
import KiwiLean.R007.OrdinaryGridHardTransport
import KiwiLean.R007.FiniteReferencePrefactor

/-! The retained error from the actual original Gibbs construction pays
the strictly positive central-to-all comparison. The continuous hard
wall is the same countably monitored event up to a null set. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory

theorem actual_gibbs_retained_continuous_floor
    {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r:ℝ}(ar:1/sqrt 2<r)(r1:r<1)(br:packetGain<r):
    ∃ L:ℕ, ∃ c:ℝ,0<c ∧ ∀ {m:ℕ}(_hm:0<m)(_large:L*(2*L)≤m)
    {M:ℝ}(mp:0<M)(_hM:(m:ℝ)≤M)(U:ℝ→Ω→ℝ)
    (_meas:∀ t,Measurable (U t))(_cont:∀ z,Continuous (fun t=>U t z))
    (_rep:∀ t∈Icc 0 (log ((m:ℝ)+1)),J (interior (log ((m:ℝ)+1)) t)=ᵐ[P] U t),
      c*P.real {z|∀t∈Icc 0 (log ((m:ℝ)+1)),U t z≤0}≤BlockFourier.Temperature.signPrice mp m:=by
  obtain ⟨C,c0,S⟩:=actual_gibbs_grid_probability J law (g:=1/sqrt 2) le_rfl ar r1.le br 48 le_rfl
  let w:=4*C+1
  have w1:1≤w:=by dsimp [w];linarith
  have wp:0<w:=by linarith
  have wle:w≤w^48:=by simpa only [pow_one] using pow_le_pow_right₀ w1 (show 1≤48 by decide)
  have ratio:C/w^48≤1/4:=by
    apply (div_le_iff₀ (pow_pos wp 48)).mpr
    dsimp [w] at wle
    linarith
  have rp:0<r:=(by positivity:0<(1:ℝ)/sqrt 2).trans ar
  have den:0<1-(1/sqrt 2)/r:=sub_pos.mpr ((div_lt_one rp).mpr ar)
  let E:=physicalBillAmplitude r w
  have ep:0<E:=by unfold E physicalBillAmplitude;positivity
  have ηp:0< -log r:=neg_pos.mpr (log_neg rp r1)
  apply retained_grid_to_continuous_floor J law E (-log r) ep ηp
    (fun m=>PacketIndex m→unitInterval×unitInterval) (fun m=>Measure.pi fun _:PacketIndex m=>(volume:Measure unitInterval).prod volume)
  intro m hm M mp hM T T1
  obtain ⟨F,lawF,B⟩:=S hm mp hM
  refine ⟨F,lawF,?_⟩
  let Aq:={z:Ω|∀q:ℚ,J (interior T (grid T q)) z≤0}
  have Bq:=B (fun q:ℚ=>grid T q) (fun _=>0) T1 (grid_mem (by linarith:T≥0)) (fun _=>le_rfl) wp
  exact Bq.trans (by rw [mul_div_assoc]; simpa only [mul_comm (1/4:ℝ)] using
      mul_le_mul_of_nonneg_left ratio (show 0≤P.real Aq from measureReal_nonneg))

/-- The actual, unconditioned ordinary sign probability has a positive
normalized lower floor at the native finite Gaussian persistence rate.
This is not yet a leading equivalent. -/
theorem actual_gibbs_normalized_lower_floor
    {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r:ℝ}(ar:1/sqrt 2<r)(r1:r<1)(br:packetGain<r):
    ∃ θ c:ℝ,0≤θ ∧ 0<c ∧ ∃ N:ℕ, ∀ {m:ℕ}, N≤m→∀{M:ℝ}(mp:0<M),(m:ℝ)≤M→
       c≤exp (θ*log ((m:ℝ)+1))*BlockFourier.Temperature.signPrice mp m:=by
  obtain ⟨L,b,bp,Flo⟩:=actual_gibbs_retained_continuous_floor J law ar r1 br
  obtain ⟨θ,C,U,θ0,Cp,meas,cont,rep,lim⟩:=finite_reference_continuous_prefactor law
  have loglim:Tendsto (fun m:ℕ=>log ((m:ℝ)+1)) atTop atTop:=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have seq:=lim.comp loglim
  have ev:∀ᶠ m:ℕ in atTop, C/2≤exp (θ*log ((m:ℝ)+1))*
    P.real {z|∀t∈Icc 0 (log ((m:ℝ)+1)),U (log ((m:ℝ)+1)) t z≤0}:=
    ((tendsto_order.1 seq).1 _ (by linarith)).mono (fun _ h=>h.le)
  obtain ⟨N,hn⟩:=eventually_atTop.1 ev
  refine ⟨θ,b*(C/2),θ0,by positivity, max (max N (L*(2*L))) 1,?_⟩
  intro m hm M mp hM
  have floor:=Flo (by omega:0<m) (by omega:L*(2*L)≤m) mp hM
    (U (log ((m:ℝ)+1))) (meas _) (cont _) (rep _)
  have hc:=hn m (by omega:N≤m)
  calc b*(C/2)≤b*(exp (θ*log ((m:ℝ)+1))*P.real
      {z|∀t∈Icc 0 (log ((m:ℝ)+1)),U (log ((m:ℝ)+1)) t z≤0}) :=mul_le_mul_of_nonneg_left hc bp.le
       _ = exp (θ*log ((m:ℝ)+1))*(b*P.real
          {z|∀t∈Icc 0 (log ((m:ℝ)+1)),U (log ((m:ℝ)+1)) t z≤0}) :=by ring
       _ ≤ _ :=mul_le_mul_of_nonneg_left floor (exp_pos _).le

#print axioms actual_gibbs_normalized_lower_floor
#print axioms actual_gibbs_retained_continuous_floor
end KiwiLean.R007.Gaussian
