import KiwiLean.R007.WhiteUnitExcursion
import KiwiLean.R007.SingleCellWhiteMetric
/-! Genuine physical interpolation seam: k/2 times the excursion between the
integer k and k+1 has a continuous version with a scale-free polynomial tail
of arbitrary order, uniformly in k. The *entire* interval is controlled. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4b KiwiLean.P4b.Dyadic
open scoped ENNReal NNReal Topology

theorem endpoint_defect_zero (k:ℕ)(pk:0<k){u:ℝ}(e:u=(k:ℝ) ∨ u=(k:ℝ)+1):
    defectLoad k pk u=0:=by
  have E:rawDefect k u=(0:ℝ→ℝ):=by
    ext y
    by_cases h:y∈KiwiLean.R007.BlockFourier.physicalCell k
    · simp only [rawDefect,indicator_of_mem h,Pi.zero_apply]
      rcases e with rfl|rfl <;> unfold cellDefect <;> ring
    · simp [rawDefect,h]
  apply Lp.ext
  filter_upwards [(rawDefect_mem k pk u).coeFn_toLp,Lp.coeFn_zero ℝ 2 (volume:Measure ℝ)] with x he hz
  change (rawDefect_mem k pk u).toLp _ x = _
  rw [he,hz,E]

theorem physical_cell_excursion {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Lp ℝ 2 (volume:Measure ℝ)→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)(k:ℕ)(pk:0<k):
    let f:=fun t:ℝ=>(k/2:ℝ) • defectLoad k pk ((k:ℝ)+t)
    ∃ B:ℝ→Ω→ℝ,(∀t,Measurable (B t)) ∧ (∀w,Continuous (fun t=>B t w)) ∧
      (∀t,⇑(J (f t))=ᵐ[P] B t) ∧ ∀b:ℝ,∀q:ℕ,0<b→b<1→b^2=(2:ℝ)^(-(1:ℝ))→2*b^q<1→∀c:ℝ,0<c→
        P.real {w|∃t∈Icc (0:ℝ) 1,c/(1-b)<abs (B t w)}≤ (3*KiwiLean.P4b.Dyadic.moment q/(1-2*b^q))/c^q:=by
  intro f
  have K:0<(k:ℝ):=by exact_mod_cast pk
  apply white_unit_excursion J law f
  · intro s t
    change ‖(k/2:ℝ) • _ - (k/2:ℝ) • _‖≤_
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:(0:ℝ)≤k/2)]
    have H:=white_cell_lipschitz k pk ((k:ℝ)+s) ((k:ℝ)+t)
    rw [add_sub_add_left_eq_sub] at H
    exact (mul_le_mul_of_nonneg_left H (by positivity:(0:ℝ)≤k/2)).trans_eq (by field_simp [K.ne'])
  · change (k/2:ℝ) • defectLoad k pk ((k:ℝ)+0)=0
    rw [add_zero,endpoint_defect_zero k pk (Or.inl rfl),smul_zero]
  · dsimp [f];rw [endpoint_defect_zero k pk (Or.inr rfl),smul_zero]
#print axioms physical_cell_excursion
end KiwiLean.R007.BlockApprox
