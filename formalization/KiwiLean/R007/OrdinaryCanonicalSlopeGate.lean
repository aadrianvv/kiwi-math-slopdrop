import KiwiLean.R007.OrdinaryTrueToleranceOrder
/-! Genuine finite low-slope gate uniformly at the SAME exponent as the
integer graphical and conjugate-domination laws. No Gaussian-law
parameter or unknown persistence rate is supplied by the caller. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory
theorem true_low_slope_at_stationary {θ D:ℝ}(dp:0<D)(stationary:StationaryPrefactor θ D):
    ∃ C:ℝ,0<C ∧ ∃ N L:ℕ,∀ {m:ℕ}(hm:0<m),L≤m→∀{M:ℝ}(mp:0<M),(m:ℝ)≤M→∀{R:ℝ},0≤R→
      ((m:ℝ)+1)^θ*(pairLaw (expTilt M mp) m).real
        {v| -R≤cutTolerance hm (contrastRow v)/sqrt M}≤C*(1+R)^N:=by
  obtain ⟨Ω,ms,P,pr,J,law⟩:=exists_family Gaussian.Driving
  obtain ⟨Ω',ms',Q,pr',I,law'⟩:=exists_family KiwiLean.P4a.Driving
  obtain ⟨u,F,G,_,fp,gp,hard,cau,_,_,_⟩:=canonical_reference_prefactors law law'
  have U:Tendsto (fun t=>exp (u*t)*P.real (freeGrid J t)) atTop (𝓝 G):=by
    apply cau.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [stationary_grid_mass_matches law law' ht]
  have same:u=θ:=(positive_prefactor_unique gp dp U (stationary law).1).1
  subst u
  exact true_tolerance_upper_at J law fp hard
#print axioms true_low_slope_at_stationary
end KiwiLean.R007.Gaussian
