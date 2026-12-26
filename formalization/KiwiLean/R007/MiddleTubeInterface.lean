import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import KiwiLean.R007.MiddleTubeReduction
/-! Readable interfaces for uniform single-window contact and its consequence on every deep
logarithmic shell of the entire real-time horizon. The actual Gaussian theorem has no
price assumption: see FiniteMiddleTube. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
def UnitBandPrice {Ω:Type} [MeasurableSpace Ω] (P:Measure Ω) (X:ℝ→ℝ→Ω→ℝ) : Prop :=
    ∃ c:ℝ,0≤c ∧ ∀ {s T:ℝ},0≤s→s+1≤T→∀ (U:ℝ→Ω→ℝ) (b:ℝ→ℝ),
    (∀t,Measurable (U t))→(∀w,Continuous (fun t=>U t w))→
    (∀t∈Icc 0 T,X T t=ᵐ[P] U t)→Continuous b→(∀t∈Icc s (s+1),0≤b t)→
    ∀ ε:ℝ,0<ε→ε≤1/2→
    let A:={w|∀t∈Icc 0 T,U t w≤b t}
    P.real (A ∩ {w|∃x∈Icc 0 1,b (s+x)-ε≤U (s+x) w})≤c*ε*P.real A
def FullMiddleBandPrice {Ω:Type} [MeasurableSpace Ω] (P:Measure Ω) (X:ℝ→ℝ→Ω→ℝ) : Prop :=
    ∃ c:ℝ,0≤c ∧ ∀ {T q E:ℝ} {k:ℕ},1≤T→0<q→q<1→0<E→E*q^k≤1/2→
    ∀ (U:ℝ→Ω→ℝ) (b:ℝ→ℝ), (∀t,Measurable (U t))→(∀w,Continuous (fun t=>U t w))→
    (∀t∈Icc 0 T,X T t=ᵐ[P] U t)→Continuous b→(∀t∈Icc 0 T,0≤b t)→
    let A:={w|∀t∈Icc 0 T,U t w≤b t}
    P.real (A ∩ deepWitness T k (fun t w=>b t-E*q^⌊endDepth T t⌋₊≤U t w))
      ≤ (c*E*q^k/(1-q))*P.real A
theorem whole_middle_band {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsFiniteMeasure P] {X:ℝ→ℝ→Ω→ℝ}
    (given:UnitBandPrice P X):FullMiddleBandPrice P X := by
  obtain ⟨c,hc,contact⟩:=given
  refine ⟨2*c,by linarith,?_⟩
  intro T q E k ht hq h1 he small U b hm cont eq cb nn A
  exact middle_tube_of_contact hc ht hq h1 he small U b fun s hs hst e ep es=>
    contact hs hst U b hm cont eq cb (fun t ht=>nn t ⟨hs.trans ht.1,ht.2.trans hst⟩) e ep es
#print axioms whole_middle_band
end KiwiLean.R007.Gaussian
