import KiwiLean.R398.HalfRingTopo
import KiwiLean.R398.PeelSquareChain

/-!
# An unconditional probability gap on a single conformal half-ring

The uniform chain of physical rooms and the separation theorem apply
to the same chart, bank centers, and belt as the critical RSW argument.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

theorem uniformBankChains : UniformBankChains := by
  intro K _kp
  obtain ⟨n,np,fine⟩ := Pointed.subdivisions K
  let d : ℝ := max (20000*(K:ℝ)) (20000*2^(2*n))
  refine ⟨d,2*n,le_max_left _ _,?_⟩
  intro V _dom D h hp hs _mesh deep
  obtain ⟨c,l,pos,circles,link,left,right,size₀,size₁⟩ := D.rooms hp hs np fine
    ((le_max_right _ _).trans (deep false))
  exact ⟨⟨2*n,by omega,le_rfl,⟨c,l,pos,circles,link⟩,left,right,size₀,size₁⟩⟩

theorem ringGap : RingGap := ringGap_of_chains uniformBankChains

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
