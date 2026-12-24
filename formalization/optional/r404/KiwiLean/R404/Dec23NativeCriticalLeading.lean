import KiwiLean.R404.Dec23CofinalMassBands
import KiwiLean.R398.SharpOneArm

/-! The remaining assumption is explicitly and only an ordinary weak convergence
of unrooted cluster-area tests at cofinal cutoffs. No root-marked limit, local
density/atom convergence, tail amplitude, arm, pivotal or RSW estimate is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real KiwiLean.R398.Arm
open scoped Topology

theorem critical_leading_of_ordinary_band_ensemble (ordinary:OrdinaryBandApertures):
    ∃ cV:ℝ,0<cV ∧ Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)):=by
  obtain ⟨η,c,d,hη,hc,_,_,one,_⟩:=KiwiLean.R398.sharpOneArm
  exact critical_leading_of_ordinary_mass_bands hc (one.limit (lt_min hη zero_lt_one)) ordinary

#print axioms critical_leading_of_ordinary_band_ensemble
end KiwiLean.R404.Triangular.RecordCross
end
