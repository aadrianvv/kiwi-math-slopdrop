import KiwiLean.R007.OrdinaryActualPositiveFloor
/-! Remove absolutely every white-noise and reference assumption.
The terminal two-wing contrast of an actual Gibbs partition is tight
conditionally on passing every original integer cut, uniformly over M. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory

theorem terminal_grid_parameters :
    ∃r:ℝ,1/sqrt 2<r ∧ r<1 ∧ packetGain<r ∧ -log r≤1/4:=by
  let s:=max (1/sqrt 2) packetGain
  let a:=max s (exp (-(1/4:ℝ)))
  let r:=(a+1)/2
  have inv1:(1:ℝ)/sqrt 2<1:=(div_lt_one (sqrt_pos.mpr (by norm_num))).mpr Real.one_lt_sqrt_two
  have a1:a<1:=max_lt (max_lt inv1 packetGain_mem.2) (exp_lt_one_iff.mpr (by norm_num))
  have rr:a<r:=by dsimp only [r];linarith
  have r1:r<1:=by dsimp only [r];linarith
  have ar:1/sqrt 2<r:=(le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt rr)
  have br:packetGain<r:=(le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt rr)
  have e:log (exp (-(1/4:ℝ)))≤log r:=log_le_log (exp_pos _) ((le_max_right _ _).trans rr.le)
  rw [log_exp] at e
  have eh:-log r≤1/4:=by linarith only [e]
  exact ⟨r,ar,r1,br,eh⟩

theorem terminal_grid_floor {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r:ℝ}(ar:1/sqrt 2<r)(r1:r<1)(br:packetGain<r):
    ∃c:ℝ,0<c ∧ ∃ N:ℕ,∀ {m:ℕ},N≤m→∀{M:ℝ}(mp:0<M),(m:ℝ)≤M→
       let T:=log ((m:ℝ)+1)
       0<m ∧ 1≤T ∧ c*P.real {z|∀i:ℚ,J (interior T (grid T i)) z≤0}≤signPrice mp m:=by
  obtain ⟨L,lo,lp,floor⟩:=actual_gibbs_retained_continuous_floor J law ar r1 br
  obtain ⟨_,_,U,_,_,meas,cnt,rep,_⟩:=finite_reference_continuous_prefactor law
  let T:=fun m:ℕ=>log ((m:ℝ)+1)
  have loglim:Tendsto T atTop atTop:=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  obtain ⟨N,hn⟩:=eventually_atTop.1 (loglim.eventually_ge_atTop (1:ℝ))
  refine ⟨lo,lp,max (max N (L*(2*L))) 1,?_⟩
  intro m hm M mp lim
  have p:0<m:=by omega
  have time:=hn m (by omega:N≤m)
  have rawEq:{z|∀q:ℚ,J (interior (T m) (grid (T m) q)) z≤0}=ᵐ[P]
    {z|∀t∈Icc 0 (T m),U (T m) t z≤0}:=by
    filter_upwards [ae_all_iff.mpr (fun z:ℚ=>rep (T m) _ (grid_mem (zero_le_one.trans time) z))] with z eq
    apply propext
    exact (forall_congr' (fun q=>by rw [eq q])).trans
      (grid_test (zero_le_one.trans time) (Y:=fun t=>U (T m) t z) (cnt (T m) z))
  have fl:=floor p (by omega:L*(2*L)≤m) mp lim (U (T m)) (meas _)
        (cnt _) (rep _)
  refine ⟨p,time,?_⟩
  rw [measureReal_congr rawEq]
  exact fl
#print axioms terminal_grid_floor
end KiwiLean.R007.Gaussian
