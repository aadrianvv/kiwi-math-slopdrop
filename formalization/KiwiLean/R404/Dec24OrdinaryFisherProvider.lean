import KiwiLean.R404.Dec24UniformDyadicFisher
import KiwiLean.R404.Dec24PublishedFisher
/-! The exact ordinary FISHER supplier for the terminal and subterminal
shell estimates. The constants are selected before every path, and the
statement is proved also for negative raw tilts. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock
open scoped ENNReal Topology

theorem uniform_ordinary_fisher_from_nolin {ε q g η Λ c d:ℝ} (P:PublishedStrips ε q g η)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(lp:0<Λ)(dp:0<d)
    (sharp4:PowerOrder (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d))
    (p:ℝ→Bias)(band:SmallBias Λ p) : UniformOrdinaryFisher p := by
  obtain ⟨t,K,k,shield,c₀,c₁,c₂,c₃,δ,ti,Kp,kp,sp,δp,z,z1,one,two,three,all⟩:=published_uniform_fisher P amp oneWord lp dp sharp4 sharp1
  exact ⟨t,K,k,shield,c₀,c₁,c₂,c₃,δ,ti,Kp,kp,sp,δp,z,z1,one,two,three,all p band⟩
#print axioms uniform_ordinary_fisher_from_nolin
end KiwiLean.R404.Triangular.OrdinaryArms
