import KiwiLean.R007.OrdinaryGibbsOuter
import KiwiLean.R007.OrdinaryActualPositiveFloor
/-! Genuine ordinary sign probability has a two-sided sharp power law
uniform in the physical temperature. The two inequalities use the SAME
finite hard-reference limit, not separately chosen exponents. The
positive leading constant does not yet follow from this theorem. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory

theorem actual_gibbs_order_at {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {θ D:ℝ}(D0:0<D)
    (rate:Tendsto (fun t=>exp (θ*t)*P.real {z|∀q:ℚ,J (interior t (grid t q)) z≤0})
      atTop (𝓝 D)):
    ∃ c C:ℝ,0<c ∧ 0<C ∧ ∃ N:ℕ,∀ {m:ℕ},N≤m→∀{M:ℝ}(mp:0<M),(m:ℝ)≤M→
       c≤((m:ℝ)+1)^θ*signPrice mp m ∧ ((m:ℝ)+1)^θ*signPrice mp m≤C:=by
  let r:=(max (1/sqrt 2) packetGain+1)/2
  have inv1:(1:ℝ)/sqrt 2<1:=(div_lt_one (sqrt_pos.mpr (by norm_num))).mpr Real.one_lt_sqrt_two
  have max1:max (1/sqrt 2) packetGain<1:=max_lt inv1 packetGain_mem.2
  have ar:1/sqrt 2<r:=by dsimp only [r];linarith only [max1,le_max_left (1/sqrt 2) packetGain]
  have br:packetGain<r:=by dsimp only [r];linarith only [max1,le_max_right (1/sqrt 2) packetGain]
  have r1:r<1:=by dsimp only [r];linarith only [max1]
  obtain ⟨L,lo,loPos,lower⟩:=actual_gibbs_retained_continuous_floor J law ar r1 br
  obtain ⟨hi,q,hi0,_,_,upper⟩:=actual_ordinary_hard_upper J law ar r1 br
  choose B U meas cnt he rep hs using coupled_continuous_reference law
  let T:=fun m:ℕ=>log ((m:ℝ)+1)
  let Z:=fun m:ℕ=>P.real {z|∀q:ℚ,J (interior (T m) (grid (T m) q)) z≤0}
  have loglim:Tendsto T atTop atTop:=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have seq:Tendsto (fun m:ℕ=>exp (θ*T m)*Z m) atTop (𝓝 D):=rate.comp loglim
  have high:=seq.eventually (gt_mem_nhds (show D<D+1 by linarith))
  have low:=seq.eventually (lt_mem_nhds (show D/2<D by linarith))
  obtain ⟨N,hn⟩:=eventually_atTop.1 ((low.and high).and (loglim.eventually_ge_atTop (1:ℝ)))
  refine ⟨lo*(D/2),(hi+1)*(D+1),by positivity,by positivity,max (max N (L*(2*L))) 1,?_⟩
  intro m hm M mp hM
  have good:=hn m (by omega:N≤m)
  have time:1≤T m:=good.2
  have p:0<m:=by omega
  have rawEq:{z|∀q:ℚ,J (interior (T m) (grid (T m) q)) z≤0}=ᵐ[P]
    {z|∀t∈Icc 0 (T m),U (T m) t z≤0}:=by
    filter_upwards [ae_all_iff.mpr (fun z:ℚ=>rep (T m) _ (grid_mem (zero_le_one.trans time) z))] with z eq
    apply propext
    exact (forall_congr' (fun q=>by rw [eq q])).trans
      (grid_test (zero_le_one.trans time) (Y:=fun t=>U (T m) t z) (cnt (T m) z).2)
  have h₀:=lower p (by omega:L*(2*L)≤m) mp hM (U (T m)) (fun t=>(meas _ t).2) (fun z=>(cnt _ z).2) (rep _)
  have half:lo*(Z m)≤signPrice mp m:=by rw [show Z m=_ from measureReal_congr rawEq];exact h₀
  obtain ⟨_,_,ub,_⟩:=upper p mp hM time
  have power:((m:ℝ)+1)^θ=exp (θ*T m):=by
    rw [Real.rpow_def_of_pos (by positivity)];unfold T;rw [mul_comm]
  rw [power];constructor
  · exact (mul_le_mul_of_nonneg_left good.1.1.le loPos.le).trans
      ((le_of_eq (by ring:lo*(exp (θ*T m)*Z m)=exp (θ*T m)*(lo*Z m))).trans
        (mul_le_mul_of_nonneg_left half (exp_pos _).le))
  · calc _≤exp (θ*T m)*(Z m*hi):=mul_le_mul_of_nonneg_left ub (exp_pos _).le
         _=hi*(exp (θ*T m)*Z m):=by ring
         _≤hi*(D+1):=mul_le_mul_of_nonneg_left good.1.2.le hi0
         _≤(hi+1)*(D+1):=mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem genuine_ordinary_gibbs_order:
    ∃ θ c C:ℝ,0≤θ ∧ 0<c ∧ 0<C ∧ ∃ N:ℕ,∀ {m:ℕ},N≤m→∀{M:ℝ}(mp:0<M),(m:ℝ)≤M→
       c≤((m:ℝ)+1)^θ*signPrice mp m ∧ ((m:ℝ)+1)^θ*signPrice mp m≤C:=by
  obtain ⟨Ω,inst,P,prob,J,law⟩:=exists_family Driving
  let _:=inst
  let _:=prob
  obtain ⟨θ,D,θ0,D0,rate⟩:=finite_reference_prefactor law
  obtain ⟨c,C,cp,Cp,N,U⟩:=actual_gibbs_order_at J law D0 rate
  exact ⟨θ,c,C,θ0,cp,Cp,N,U⟩

#print axioms genuine_ordinary_gibbs_order
end KiwiLean.R007.Gaussian
