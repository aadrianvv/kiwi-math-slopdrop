import KiwiLean.R007.UniversalCapReadout
import KiwiLean.R007.RawIntervalCap
/-! Raw Brownian increments on any fixed cap are jointly readable
from its positions, with *the same Borel decoder* across all horizons
and isonormal realizations. No conditioning or continuity of that decoder
is assumed. The common probability-one set below is only over the requested
countable family of actual Brownian increments. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal

theorem brownian_cap_decoder {I κ:Type} [Countable κ] {Ω:I→Type} [∀i,MeasurableSpace (Ω i)]
    {P:∀i,Measure (Ω i)} (J:∀i,Driving →ₗᵢ[ℝ] Lp ℝ 2 (P i)) (c:I→ℝ) (o:I→Option ℝ)
    {a b:ℝ} (ins:∀i T,o i=some T→0≤c i+a ∧ c i+b≤T) (l r:κ→ℝ)
    (al:∀j,a<l j) (rb:∀j,r j<b):
    ∃ B:(Icc a b→ℝ)→(κ→ℝ),Measurable B ∧ ∀i,∀ᵐw ∂P i,
    B (fun t:Icc a b=>J i (observedAt (o i) (c i+t.val)) w)=
      (fun j=>J i (whiteShift (c i) (capIndicator (l j) (r j))) w):=by
  choose d m h using (fun j=>universal_cap_readout J c o ins (actual_interval_in_position_span (al j) (rb j)))
  refine ⟨fun z j=>d j z,Measurable.of_eval m,fun i=>?_⟩
  filter_upwards [ae_all_iff.mpr (fun j=>h j i)] with w eq
  exact funext eq
#print axioms brownian_cap_decoder
end KiwiLean.R007.Gaussian
