import KiwiLean.R007.WindowRestriction
import KiwiLean.R007.LocalUniformSampler
/-! An incomplete dyadic packet can be decoded from only its ACTUAL
local Gaussian cells and one fresh uniform. No auxiliary Brownian cells
past an early/terminal boundary are ever read from the ambient white
sheet. One sampler works on every standard or nonstandard externally
marked probability space and all even moment orders simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.R007.BlockFourier KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory
def windowRates {n:ℕ}(h:ℕ→ℝ)(hp:∀i,0<h i):Fin n→unitInterval:=fun i=>expSuccess (h i.val) (hp _)
def windowVars (h:ℕ→ℝ)(hp:∀i,0<h i):ℕ→NNReal:=fun i=>letterVariance (expSuccess (h i) (hp _)) (h i)
def WindowSampler (n:ℕ)(h:ℕ→ℝ)(hp:∀i,0<h i):Prop:=
    ∃sample:(Fin n→ℝ)→unitInterval→((Fin n→ℕ)×ℝ),
    Measurable (Function.uncurry sample) ∧
    ∀{Ω:Type} [MeasurableSpace Ω] (P:Measure Ω) [IsProbabilityMeasure P]
      (g:Ω→Fin n→ℝ)(_G:MeasurePreserving g P (normalCells (windowVars h hp) n)),
      let Q:=P.prod (volume:Measure unitInterval)
      let out:=fun z:Ω×unitInterval=>sample (g z.1) z.2
      MeasurePreserving (fun z=>(out z).1) Q (blockLaw (windowRates h hp)) ∧
      (∀ᵐz ∂Q, 0≤(out z).2 ∧ ∀t≤n, |pref (observedError h hp (out z).1 (g z.1)) t|≤(out z).2) ∧
      ∀p:ℕ,96≤p→Even p→Integrable (fun z=>(out z).2^p) Q ∧
         (∫z,(out z).2^p ∂Q)≤slabC p*((2*(n:ℝ))^((1/2:ℝ)-1/192))^p
theorem make_window_sampler {W:Type} [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {n:ℕ}(h:ℕ→ℝ)(hp:∀i,0<h i)(μ:Measure W)[IsProbabilityMeasure μ]
    (x:W→Fin n→ℕ)(g0:W→Fin n→ℝ)(f0:W→ℝ)
    (X:MeasurePreserving x μ (blockLaw (windowRates h hp)))
    (Y:MeasurePreserving g0 μ (normalCells (windowVars h hp) n))
    (meas:Measurable f0)
    (control:∀w:W,0≤f0 w ∧ ∀t≤n,|pref (observedError h hp (x w) (g0 w)) t|≤f0 w)
    (price:∀p:ℕ,96≤p→Even p→Integrable (fun w=>f0 w^p) μ ∧
       (∫w,f0 w^p ∂μ)≤slabC p*((2*(n:ℝ))^((1/2:ℝ)-1/192))^p):
    WindowSampler n h hp:=by
  obtain ⟨S,ms,law⟩:=sample_given_statistic μ g0 Y.measurable
  let f:=fun (v:Fin n→ℝ)(u:unitInterval)=>(x (S v u),f0 (S v u))
  refine ⟨f,(X.measurable.comp ms).prodMk (meas.comp ms),?_⟩
  intro Ω _ P _ g SG Q out
  have same:MeasurePreserving g P (μ.map g0):=by rw [Y.map_eq];exact SG
  obtain ⟨M,E⟩:=law P g same
  refine ⟨X.comp M,?_,?_⟩
  · filter_upwards [E] with ω eq
    let w:=S (g ω.1) ω.2
    have H:g0 w=g ω.1:=eq
    change 0≤f0 w ∧ ∀t≤n,|pref (observedError h hp (x w) (g ω.1)) t|≤f0 w
    rw [←H];exact control w
  · intro p hl he
    have a:=price p hl he
    have b: (∫z,(out z).2^p ∂Q)=(∫w,(f0 w)^p ∂μ):=
      M.hasLaw.integral_comp (f:=fun w=>f0 w^p) (meas.pow_const p).aestronglyMeasurable
    exact ⟨M.hasLaw.integrable_comp (f:=fun w=>f0 w^p) a.1,b.trans_le a.2⟩
#print axioms make_window_sampler
end KiwiLean.R007.BlockApprox
