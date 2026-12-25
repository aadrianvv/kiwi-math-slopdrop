import KiwiLean.R007.ThreeGridMeasure
import KiwiLean.R007.SoftWindowTail
/-! Uniform approximation of the true continuously monitored soft wall by
fixed endcaps on either side of a growing hard middle. This compares the
untruncated and truncated probabilities on the same true finite white sheet. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal

def softMass {Ω:Type} [MeasurableSpace Ω] (P:Measure Ω) (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P))
    (T D η : ℝ) : ℝ := P.real {w|∀q:ℚ,J (interior T (grid T q)) w≤softProfile T D η (grid T q)}

def cappedMass {Ω:Type} [MeasurableSpace Ω] (P:Measure Ω) (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P))
    (L S D η : ℝ) : ℝ := P.real {w|∀i,J (interior (L+S+L) (capTime L S i)) w≤capThreshold L D η i}

theorem soft_vs_caps {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {η:ℝ} (hη:0<η) : ∃ c:ℝ,0≤c ∧ ∀ {D S:ℝ},0≤D → 0≤S → ∀L:ℕ,1≤(L:ℝ)+S+L →
       cappedMass P J L S D η ≤ softMass P J (L+S+L) D η ∧
       softMass P J (L+S+L) D η ≤ exp (c*D*exp (-η)^L/(1-exp (-η))) * cappedMass P J L S D η := by
  obtain ⟨c,hc,C⟩:=finite_soft_tail law hη
  refine ⟨c,hc,?_⟩;intro D S hD hS L hT
  let T:ℝ:=L+S+L
  let t:=capTime L S
  let k:=capThreshold L D η
  have hL:0≤(L:ℝ):=Nat.cast_nonneg _
  have m : softMass P J T D η = P.real {w|∀i:CapIndex,J (interior T (t i)) w ≤ softProfile T D η (t i)} :=
    three_grid_measure law hL hS (soft_profile_cont T D η)
  change cappedMass P J L S D η≤softMass P J T D η ∧ softMass P J T D η≤_
  rw [m]; constructor
  · apply measureReal_mono _ (measure_ne_top P _)
    exact fun w h i=>(h i).trans (cap_uses_tail hS hD L i).2
  · have E:= C hT hD L t (fun _=>0) (cap_time_mem hL hS) (fun _=>le_rfl)
    simp only [zero_add] at E
    refine E.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    apply measureReal_mono _ (measure_ne_top P _)
    exact fun w h i=>(h i).trans (cap_uses_tail hS hD L i).1
#print axioms soft_vs_caps
end KiwiLean.R007.Gaussian
