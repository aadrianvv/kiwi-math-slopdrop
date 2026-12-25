import KiwiLean.R007.OrdinaryGibbsPowerOrder
import KiwiLean.R007.CanonicalHardReference
import KiwiLean.R007.StationaryUpper
/-! Identify the actual uniform Durfee power with the original canonical
stationary cusp exponent, rather than merely some nonnegative rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory

theorem stationary_grid_mass_matches {Ω Ω':Type}[MeasurableSpace Ω][MeasurableSpace Ω']
    {P:Measure Ω}{Q:Measure Ω'}[IsProbabilityMeasure P][IsProbabilityMeasure Q]
    {J:Gaussian.Driving→ₗᵢ[ℝ]Lp ℝ 2 P}{I:KiwiLean.P4a.Driving→ₗᵢ[ℝ]Lp ℝ 2 Q}
    (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law':∀ u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q){T:ℝ}(ht:0≤T):
    P.real (freeGrid J T)=Q.real (window (state I hidden) readout (grid T) 0):=by
  let E:Set ((ℚ⊕Bool)→ℝ):={x|∀i:ℚ,x (.inl i)≤0}
  have me:MeasurableSet E:=by
    simp only [E,ofPred_forall]
    exact MeasurableSet.iInter (fun q:ℚ=>measurableSet_le (measurable_pi_apply (X:=fun _:ℚ⊕Bool=>ℝ) (.inl q)) measurable_const)
  have H:=congrArg ENNReal.toReal ((white_causal_joint_law law law' ht).measure_mem_eq (s:=E) me)
  change P.real (freeGrid J T)=Q.real {z|∀i:ℚ,I ((hidden 0).load (grid T i)) z≤0} at H
  change P.real (freeGrid J T)=Q.real {z|∀i:ℚ,I ((hidden 0).load (0+grid T i)) z≤0}
  simpa only [zero_add] using H

theorem ordinary_at_stationary_exponent {θ D:ℝ}(dp:0<D)(stationary:StationaryPrefactor θ D):
    ∃ c C:ℝ,0<c ∧ 0<C ∧ ∃ N:ℕ,∀{m:ℕ},N≤m→∀{M:ℝ}(mp:0<M),(m:ℝ)≤M→
       c≤((m:ℝ)+1)^θ*signPrice mp m ∧ ((m:ℝ)+1)^θ*signPrice mp m≤C:=by
  obtain ⟨Ω,ms,P,pr,J,law⟩:=exists_family Gaussian.Driving
  obtain ⟨Ω',ms',Q,pr',I,law'⟩:=exists_family KiwiLean.P4a.Driving
  obtain ⟨u,F,G,_,fp,gp,hard,cau,_,_,_⟩:=canonical_reference_prefactors law law'
  have U:Tendsto (fun t=>exp (u*t)*P.real (freeGrid J t)) atTop (𝓝 G):=by
    apply cau.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [stationary_grid_mass_matches law law' ht]
  have same:u=θ:=(positive_prefactor_unique gp dp U (stationary law).1).1
  subst u
  exact actual_gibbs_order_at J law fp hard

theorem canonical_ordinary_gibbs_order:
    ∃ θ D:ℝ,0<θ ∧ θ≤1/2 ∧ 0<D ∧ StationaryPrefactor θ D ∧
    ∃ c C:ℝ,0<c ∧ 0<C ∧ ∃ N:ℕ,∀{m:ℕ},N≤m→∀{M:ℝ}(mp:0<M),(m:ℝ)≤M→
       c≤((m:ℝ)+1)^θ*signPrice mp m ∧ ((m:ℝ)+1)^θ*signPrice mp m≤C:=by
  obtain ⟨θ,D,t0,t1,dp,rate,_⟩:=stationary_upper
  exact ⟨θ,D,t0,t1,dp,rate,ordinary_at_stationary_exponent dp rate⟩

#print axioms canonical_ordinary_gibbs_order
end KiwiLean.R007.Gaussian
