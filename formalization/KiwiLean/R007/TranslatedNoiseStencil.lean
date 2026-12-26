import KiwiLean.R007.RawWhiteTranslation
import KiwiLean.R007.RawPositionSpan
/-! One and the same Borel position test recovers a given compactly
supported raw noise at every translated microscopic or macroscopic end,
for either the truncated or stationary field. In particular its choice
does not depend on the conditioned horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal

theorem translate_noise_cell (c t h:ℝ):whiteShift c (cellLoad t h)=cellLoad (c+t) h:=by
  simp only [cellLoad,map_sub,map_smul,shifted_load,add_assoc,add_sub_assoc]

def observedAt : Option ℝ → ℝ → Driving
  | none => load
  | some T => interior T

theorem translated_stencil {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (c t h:ℝ) (o:Option ℝ) (hh:0≤h)
    (inside:∀T,o=some T→0≤c+t-h ∧ c+t+h≤T):
    ∀ᵐw ∂P,(exp (h/2)+exp (-h/2))*J (observedAt o (c+t)) w-J (observedAt o (c+(t+h))) w-
      J (observedAt o (c+(t-h))) w=J (whiteShift c (cellLoad t h)) w:=by
  rw [translate_noise_cell]
  cases e:o with
  | none =>
    filter_upwards [(noise_cell_readout J (c+t) h).symm] with w H
    simpa only [observedAt,add_assoc,add_sub_assoc] using H
  | some T =>
    obtain ⟨hl,hr⟩:=inside T e
    filter_upwards [(finite_noise_cell_readout J hh hl hr).symm] with w H
    simpa only [observedAt,add_assoc,add_sub_assoc] using H
#print axioms translate_noise_cell
#print axioms translated_stencil
end KiwiLean.R007.Gaussian
