import KiwiLean.R007.TerminalBridgeTightness
import KiwiLean.R007.PhysicalTailOscillation
/-! Opposite-wing pricing removes the last εM letters of a macroscopic
cut test at cost O(ε/r²), *relative to the possibly rare early
acceptance*. The actual opposite wing is retained in the exact
integer area constraint. The early event can involve arbitrary
other tests and noises, without an independence assumption inside it. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal

theorem opposite_wing_tail_price {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SFinite μ]
    (B:Set Ω) (hB:MeasurableSet B) (h:ℕ→ℝ) (hp:∀j,0<h j) (d:ℕ) (hb:∀j∈range d,h j≤1)
    (T:(Ω×(Fin d→ℕ))→ℕ) (mT:Measurable T) (M:ℝ) (hM:0<M) (C:ℝ) (N k:ℕ)
    (hN:1≤N) (endp:((k+2*N:ℕ):ℝ)≤C*M) (n:ℕ) {t:ℝ} (ht:0<t):
    let ν:=blockLaw (fun i:Fin d=>expSuccess (h i.val) (hp i.val))
    let ρ:=bridgePacket (boltzTilt M hM) k (2*N)
    ((μ.prod ν).prod ρ) {z|(z.1.1∈B ∧ t≤physicalExcursion h hp d z.1.2) ∧
          T z.1+blockCharge (k+1) z.2=n}
      ≤atomFee C N*(μ B*ENNReal.ofReal (4*((d:ℝ)*(exp 1)^2)/t^2)):=by
  intro ν ρ
  let :IsProbabilityMeasure ν:=by dsimp only [ν,blockLaw];infer_instance
  let D:Set (Fin d→ℕ):={v|t≤physicalExcursion h hp d v}
  have cap:ν D≤ENNReal.ofReal (4*((d:ℝ)*(exp 1)^2)/t^2):=by
    simpa only [ofReal_measureReal (μ:=ν) (s:=D) (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (show ν.real D≤_ from true_tail_price h hp d hb ht)
  have R:=whole_packet_cap (μ.prod ν) T mT (B ×ˢ D) (hB.prod (Set.to_countable D).measurableSet)
    M hM C N k hN endp n
  rw [Measure.prod_prod] at R
  exact R.trans (mul_le_mul_right (mul_le_mul_right cap (μ B)) (atomFee C N))

#print axioms opposite_wing_tail_price
end KiwiLean.R007.BlockFourier
