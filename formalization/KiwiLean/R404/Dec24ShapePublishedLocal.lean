import KiwiLean.R404.Dec24ShapeOneScale
import KiwiLean.R404.Dec24PublishedFisher
import KiwiLean.R404.Dec24ShapeTwentyBias
/-! The local mass and the independent root arm uniformly over the entire
compact raw-bias window. The only Nolin scale invoked is 20R. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory OrdinaryArms Clock
open scoped ENNReal Topology
theorem published_local_mass {ε q g h Λ c d δ:ℝ} (P:PublishedStrips ε q g h)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(lp:0<Λ)(dp:0<d)(δp:0<δ)
    (sharp4:PowerOrder (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)):
    ∃b:ℝ,0<b ∧ ∃D:ℝ,0≤D ∧ ∀ᶠ R:ℝ in atTop,∀p:Bias, |(p:ℝ)-1/2| * R^(3/4:ℝ)≤Λ →
      0<⌊R⌋₊ ∧ (siteLaw p).real (annularLight (5*⌊R⌋₊) ⌈b*(⌊R⌋₊:ℝ)^volumeExponent⌉₊)≤δ ∧
        (siteLaw p).real (fullPlaneArm 0 ⌊R⌋₊)≤D*R^(-armExponent):=by
  have pos:0<Λ*(20:ℝ)^(3/4:ℝ):=by positivity
  obtain ⟨t,K,k,shield,q₀,a,b,c₃,e,ti,Kp,kp,_,_,Q,Q1,ap,bp,cp,all⟩:=
    published_uniform_fisher P amp oneWord pos dp sharp4 sharp1
  apply one_scale_local_and_arm (shield:=shield) ti Kp kp Q Q1 ap bp cp δp
  exact twenty_floor_test (Test:=fun s p=>FisherPublishedInputs s t p K k shield q₀ a b c₃) lp (fun f hf=>(all f hf).mono fun _ data=>data.2.2)
#print axioms published_local_mass
end KiwiLean.R404.Triangular.Shape
