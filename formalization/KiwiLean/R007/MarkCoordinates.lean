import KiwiLean.P4a.MarkovFuture
/-! Project a path stopped at its right cut onto the whole past of its left cut and onto any prescribed monitoring family between the two cuts. The filtration is never enlarged. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter KiwiLean.P4a
variable {Ω S : Type} [MeasurableSpace S]
def earlierPrior (t : ℝ) (ht : 0≤t) (z : Prior S) (x : Iic (0:ℝ)) : S :=
  z ⟨x-t,sub_nonpos.mpr (x.2.trans ht)⟩
def cutCoordinates {ι : Type} {t : ℝ} (r : ι → ℝ) (hr : ∀ i, r i≤t) (z : Prior S) (i : ι) : S :=
  z ⟨r i-t,sub_nonpos.mpr (hr i)⟩
theorem measurable_earlierPrior (t : ℝ) (ht : 0≤t) : Measurable (earlierPrior (S:=S) t ht) :=
  Measurable.of_eval fun _ => measurable_pi_apply _
theorem measurable_cutCoordinates {ι : Type} {t : ℝ} (r : ι → ℝ) (hr : ∀ i, r i≤t) :
    Measurable (cutCoordinates (S:=S) r hr) := Measurable.of_eval fun _ => measurable_pi_apply _
omit [MeasurableSpace S] in
theorem earlierPrior_at (Z : ℝ → Ω → S) {t : ℝ} (ht : 0≤t) (w : Ω) :
    earlierPrior t ht (prior Z t w) = prior Z 0 w := by
  funext i
  change Z (t+((i:ℝ)-t)) w = Z (0+i) w
  rw [zero_add,show t+((i:ℝ)-t)=i by ring]
omit [MeasurableSpace S] in
theorem cutCoordinates_at (Z : ℝ → Ω → S) {ι : Type} {t : ℝ} (r : ι → ℝ) (hr : ∀ i, r i≤t) (w : Ω) :
    cutCoordinates r hr (prior Z t w) = fun i => Z (r i) w := by
  funext i
  change Z (t+(r i-t)) w = _
  rw [show t+(r i-t)=r i by ring]
#print axioms earlierPrior_at
#print axioms cutCoordinates_at
end KiwiLean.R007.Gaussian
