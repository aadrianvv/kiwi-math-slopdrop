import KiwiLean.R033.EscapeLimit
import KiwiLean.R033.DoublePriceLimit
import KiwiLean.R033.SechDoubling
import KiwiLean.R033.SechBrownianQuarter

/-! The stationary sech survival has a positive pure exponential equivalent at its persistence rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem sech_join_limit (G : PathLaw stationary) :
    ∃ c : ℝ, 1 ≤ c ∧ Tendsto (fun t => survival G.samples G.μ (2*t) /
      survival G.samples G.μ t ^ 2) atTop (𝓝 c) := by
  obtain ⟨F⟩ := exists_fbm (1/2) (by constructor <;> norm_num)
  obtain ⟨c,hc⟩ := limit_of_all_escapes (fun t => survival G.samples G.μ (2*t) /
    survival G.samples G.μ t ^ 2) (fun _ hu => sech_join_seq F G hu)
  refine ⟨c,ge_of_tendsto hc ?_,hc⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [le_div_iff₀ (pow_pos (sech_survival_pos G ht) 2),one_mul,sq,two_mul]
  exact sech_supermul G ht ht

theorem sech_prefactor (G : PathLaw stationary) {β : ℝ}
    (rate : HasRate G.samples G.μ β) : SechPrefactor G β := by
  obtain ⟨c,cp,join⟩ := sech_join_limit G
  exact sech_prefactor_of_doubling G rate (zero_lt_one.trans_le cp) join

theorem sech_absolute_equivalent (G : PathLaw stationary) :
    ∃ β : ℝ, β ∈ Icc (1/8:ℝ) (1/4) ∧ HasRate G.samples G.μ β ∧ SechPrefactor G β := by
  obtain ⟨β,br,rate⟩ := sech_rate_bracket G
  exact ⟨β,br,rate,sech_prefactor G rate⟩

#print axioms sech_absolute_equivalent
end KiwiLean.R033
