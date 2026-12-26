import KiwiLean.R007.ExponentialRounding
import KiwiLean.R007.TerminalAtom
/-! Genuine joint exponential coupling, not just one-dimensional
identities. The same noise drives every prefix and every test weight. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter

def expNoise (d:ℕ) : Measure (Fin d→ℝ) := Measure.pi fun _=>unitExp

instance {d:ℕ} : IsProbabilityMeasure (expNoise d) := by unfold expNoise; infer_instance

theorem expNoise_nonnegative (d:ℕ) :
    ∀ᵐx ∂expNoise d, ∀i,0≤x i := by
  apply ae_all_iff.mpr;intro i
  exact Measure.tendsto_eval_ae_ae (μ:=fun _:Fin d=>unitExp) unitExp_nonnegative

theorem joint_rounded_law {d:ℕ} (h:Fin d→ℝ) (hh:∀i,0<h i) :
    (expNoise d).map (fun x i=>rounded (h i) (x i)) =
    blockLaw (fun i=>expSuccess (h i) (hh i)) := by
  unfold expNoise blockLaw
  rw [Measure.pi_map_pi (f:=fun i=>rounded (h i)) (fun i=>(measurable_rounded (h i)).aemeasurable)]
  simp_rw [rounded_unitExp_law _ (hh _)]

theorem boltzmann_success_as_exp (M:ℝ) (hM:0<M) (j:ℕ) :
    geomSuccess (boltzTilt M hM) j = expSuccess (((j:ℝ)+1)/M) (by positivity) := by
  apply Subtype.ext
  change 1 - Real.exp (-1/M)^(j+1) = 1 - Real.exp (-(((j:ℝ)+1)/M))
  rw [←Real.exp_nat_mul]; push_cast; congr 2; ring

/-- An entire true Boltzmann side array is realized on the same
common iid exponential field, for all floor widths. -/
theorem boltzmann_round_coupling (M:ℝ) (hM:0<M) (k d:ℕ) :
    (expNoise d).map (fun x i=>rounded (((k+i.val:ℕ)+1:ℝ)/M) (x i)) =
      blockLaw (fun i=>geomSuccess (boltzTilt M hM) (k+i.val)) := by
  simp_rw [boltzmann_success_as_exp M hM]
  exact joint_rounded_law _ (fun i=>by positivity)

/-- A.s. uniform, simultaneous over every subset (hence every prefix)
and every real test weight. -/
theorem weighted_rounding_all_tests {d:ℕ} (h:Fin d→ℝ) (hh:∀i,0<h i) :
    ∀ᵐx ∂expNoise d, ∀(s:Finset (Fin d)) (w:Fin d→ℝ),
    |(∑i∈s,w i*(h i*centeredGeo (expSuccess (h i) (hh i)) (rounded (h i) (x i)))) -
        (∑i∈s,w i*(x i-1))| ≤ ∑i∈s,|w i| * h i := by
  filter_upwards [expNoise_nonnegative d] with x hx s w
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑i∈s,|w i*(h i*centeredGeo (expSuccess (h i) (hh i)) (rounded (h i) (x i))) - w i*(x i-1)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := sum_le_sum fun i _=>by
      rw [←mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (centered_round_error (hh i) (hx i)) (abs_nonneg _)

/-- The early-window bound of §3, uniform in all prefixes of the
block i=1,...,d at the actual Boltzmann temperature M. -/
theorem early_wing_uniform (M:ℝ) (hM:0<M) (d:ℕ) :
    ∀ᵐx ∂expNoise d, ∀s:Finset (Fin d),
    |(∑i∈s,(((i.val:ℝ)+1)/M)*centeredGeo (geomSuccess (boltzTilt M hM) i.val)
          (rounded (((i.val:ℝ)+1)/M) (x i))) - ∑i∈s,(x i-1)| ≤ (d:ℝ)^2/M := by
  let h(i:Fin d) := ((i.val:ℝ)+1)/M
  have hp (i:Fin d):0<h i:=by dsimp [h];positivity
  filter_upwards [weighted_rounding_all_tests h hp] with x hx s
  specialize hx s (fun _=>1)
  simp only [one_mul, abs_one] at hx
  simp_rw [boltzmann_success_as_exp M hM]
  apply hx.trans
  calc
    _ ≤ ∑_i∈s,(d:ℝ)/M := sum_le_sum fun i _=>by
      apply div_le_div_of_nonneg_right _ hM.le
      exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    _ = (s.card:ℝ)*((d:ℝ)/M) := by simp
    _ ≤ (d:ℝ)*((d:ℝ)/M) := mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.card≤d by simpa using s.card_le_univ)) (by positivity)
    _ = _ := by ring

#print axioms boltzmann_round_coupling
#print axioms early_wing_uniform
end KiwiLean.R007.BlockFourier
