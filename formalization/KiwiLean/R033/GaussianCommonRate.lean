import KiwiLean.R033.GaussianExponentTransfer
import KiwiLean.R033.GaussianDriftLower
import KiwiLean.R033.SechRate
/-! Honest common stationary exponent for the two actual iid Gaussian
Kac laws: a four-window lower power at mean zero, a two-window lower
power at nonzero mean. No persistence rate, approximation of the original
polynomial, exact value 3/16 or existence of a prefactor is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Filter Set Real KiwiLean.P4b
open scoped ENNReal ProbabilityTheory Topology
theorem two_power_lower {p:ℝ→ℝ} {C b ε:ℝ} (hC:0<C) (ep:0<ε)
    (pos:∀ᶠt in atTop,0<p t)
    (rate:Tendsto (fun t=>-log (p t)/t) atTop (𝓝 b)):
    ∀ᶠm:ℕ in atTop,(linearDegree C m)^(-(2*b+ε))≤(p (log (linearDegree C m)))^2 := by
  filter_upwards [four_power_lower hC (show 0<2*ε by linarith) pos rate] with m h
  apply (sq_le_sq₀ (rpow_nonneg (linearDegree_pos hC m).le _) (sq_nonneg _)).mp
  calc
    ((linearDegree C m)^(-(2*b+ε)))^2 = (linearDegree C m)^(-(4*b+2*ε)) := by
      rw [rpow_def_of_pos (linearDegree_pos hC m),←exp_nat_mul,rpow_def_of_pos (linearDegree_pos hC m)]
      congr 1;push_cast;ring
    _ ≤ _ := h
    _ = _ := by ring

variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
theorem gaussian_two_exponents (h:NormalCoeffs a μ) (L:PathLaw stationary):
    ∃b:ℝ,0≤b ∧ HasRate L.samples L.μ b ∧
    (∀ε:ℝ,0<ε→∀ᶠm:ℕ in atTop,(parityMass/4)*(linearDegree (32/parityMass) m)^(-(4*b+ε))≤
      μ.real {ω|Avoid (kac (2*m+1) (fun j=>a j ω))}) ∧
    (∀d:ℝ,0<d→∃c:ℝ,0<c ∧ ∀ε:ℝ,0<ε→∀ᶠm:ℕ in atTop,c*(linearDegree (32/parityMass) m)^(-(2*b+ε))≤
      μ.real {ω|Avoid (kac (2*m+1) (fun j=>d-a j ω))}) := by
  obtain ⟨b,hb,hr⟩:=sech_rate_exists L
  have pos : ∀ᶠt:ℝ in atTop, 0<survival L.samples L.μ t := (eventually_ge_atTop (0:ℝ)).mono fun _ ht=>sech_survival_pos L ht
  have rate : HasRate L.samples L.μ b := ⟨pos,hr⟩
  refine ⟨b,hb,rate,fun _ e=>gaussian_avoidance_lower_exponent h L rate e,?_⟩
  intro d hd
  obtain ⟨c,hc,B⟩:=gaussian_nonzero_mean_avoidance_lower h L hd
  refine ⟨c,hc,?_⟩;intro ε ep
  have ck:0<32/parityMass:=div_pos (by norm_num) parityMass_pos
  filter_upwards [two_power_lower ck ep pos hr,B] with m H V
  simp only [chartScale_eq] at V
  exact (mul_le_mul_of_nonneg_left H hc.le).trans V
#print axioms gaussian_two_exponents
end KiwiLean.R033

