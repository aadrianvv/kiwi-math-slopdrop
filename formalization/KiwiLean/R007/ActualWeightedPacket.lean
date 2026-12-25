import KiwiLean.R007.AnyWindowStrongCoupling
import KiwiLean.R007.WeightedPrefix
/-! Genuine finite-scale manuscript (6) at every tested threshold
simultaneously, with its spatial min(1,k/L) factor, for the ACTUAL
positive-temperature geometric sequence and the actual white-noise
cells on the indicated interval. A single Borel envelope is measured
using just these cells and a single independent unit uniform. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.R007.BlockFourier KiwiLean.R033
open scoped ENNReal MeasureTheory ProbabilityTheory
def physicalScale (M:ℝ)(L i:ℕ):ℝ:=((L:ℝ)+i)/M
theorem physical_rate_pos {M:ℝ}(mp:0<M){L:ℕ}(lp:0<L)(i:ℕ):0<physicalScale M L i:=by
  dsimp only [physicalScale];have B:0<(L:ℝ):=by exact_mod_cast lp
  positivity
theorem physical_rate_cap {M:ℝ}(mp:0<M){L n:ℕ}(B:((L+n:ℕ):ℝ)≤M)(i:ℕ)(hi:i<n):physicalScale M L i≤1:=by
  apply (div_le_one mp).mpr;push_cast at B
  have H : (i:ℝ) ≤ n := by exact_mod_cast hi.le
  linarith

theorem actual_weighted_packet {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    (M:ℝ)(mp:0<M)(n L:ℕ)(hn:0<n)(lp:0<L)(rangeCap:((L+n:ℕ):ℝ)≤M)
    (J:Lp ℝ 2 (volume:Measure ℝ)→ₗᵢ[ℝ]Lp ℝ 2 P)
    (hJ:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    let h:=physicalScale M L;let hp:=fun i=>physical_rate_pos mp lp i
    let W:=fun w:Ω=>fun i:Fin n=>J (weightedCellLoad L i.val h) w
    let Q:=P.prod (volume:Measure unitInterval)
    ∃sample:(Fin n→ℝ)→unitInterval→((Fin n→ℕ)×ℝ),
       Measurable (Function.uncurry sample) ∧
       let out:=fun z:Ω×unitInterval=>sample (W z.1) z.2
       MeasurePreserving (fun z=>(out z).1) Q (blockLaw (windowRates h hp)) ∧
       (∀ᵐz ∂Q,0≤(out z).2 ∧ ∀k:ℕ,
         |∑i∈range n,rowWeight k L i*observedError h hp (out z).1 (W z.1) i|≤
             min 1 ((k:ℝ)/L)*(out z).2) ∧
       ∀p:ℕ,96≤p→Even p→Integrable (fun z=>(out z).2^p) Q ∧
         (∫z,(out z).2^p ∂Q)≤slabC p*((2*(n:ℝ))^((1/2:ℝ)-1/192))^p:=by
  intro h hp W Q
  obtain ⟨sample,ms,law,control,price⟩:=terminal_window_path n L hn h hp (physical_rate_cap mp rangeCap) J hJ
  refine ⟨sample,ms,law,?_,price⟩
  filter_upwards [control] with z hz
  exact ⟨hz.1,fun k=>actual_durfee_weighted_error k L n lp _ _ hz.2⟩
#print axioms actual_weighted_packet
end KiwiLean.R007.BlockApprox
