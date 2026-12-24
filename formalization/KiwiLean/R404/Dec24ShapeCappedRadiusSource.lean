import KiwiLean.R404.Dec24ShapePublishedLocal
import KiwiLean.R404.Dec24ShapeMacroscopicTail
/-! K1613, equation (6): all real observation radii and a finite population
cap, from the printed ordinary-scale inputs. No RSW or independent-arm
estimate is assumed at the varying scale K R. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory OrdinaryArms Clock
open scoped ENNReal Topology
theorem capped_radius_from_published {ε q g h Λ c d v:ℝ} (P:PublishedStrips ε q g h)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(lp:0<Λ)(dp:0<d)(vp:0≤v)
    (sharp4:PowerOrder (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)):
    ∃C:ℝ,0≤C ∧ ∀ᶠ R:ℝ in atTop,∀p:Bias, |(p:ℝ)-1/2| * R^(3/4:ℝ)≤Λ → ∀K:ℝ,1≤K→
      (siteLaw p).real {ω:Config|ENNReal.ofReal (K*R)≤clusterRadius ω ∧
        clusterVolume ω≤((⌊v*R^volumeExponent⌋₊:ℕ):ℕ∞)} ≤ C*R^(-armExponent)*Real.exp (-(shapeRate*K)):=by
  obtain ⟨b,bp,D,Dp,loc⟩:=published_local_mass P amp oneWord lp dp (by norm_num:0<(200000:ℝ)⁻¹) sharp4 sharp1
  obtain ⟨C,Cp,price⟩:=capped_radius_from_local bp Dp vp
  refine ⟨C,Cp,?_⟩
  filter_upwards [loc,eventually_ge_atTop (2:ℝ)] with R Q RR p band K Kp
  obtain ⟨_,tiny,arm⟩:=Q p band
  exact price R RR p tiny arm K Kp
#print axioms capped_radius_from_published
end KiwiLean.R404.Triangular.Shape
