import KiwiLean.P4a.MolchanRecord

/-! A positive gain forces the full maximum into the first unit
interval. Truncating the supremum of that interval costs an arbitrarily
high inverse power, with no union bound over the rest of the path. -/
namespace KiwiLean.P4a.Molchan
open MeasureTheory ProbabilityTheory Set Real
open KiwiLean.P4b
open scoped unitInterval
noncomputable section

variable {h T L : ℝ} (F : FBM h)

private theorem attained_early (hT : 1 < T) (ω : F.Ω) (hg : 0 < gain F T ω) :
    top (F.block T ω) ≤ ‖F.block 1 ω‖ ∧ gain F T ω ≤ 2*‖F.block 1 ω‖ := by
  obtain ⟨z,hz⟩ := occurs (F.block T ω)
  change F.B (T*z) ω = _ at hz
  have hp := zero_lt_one.trans hT
  have hl : T*z ≤ 1 := by
    by_contra! h
    have hu := rest_bound F hT ω (t := T*z) ⟨h.le,mul_le_of_le_one_right hp.le z.2.2⟩
    unfold gain at hg
    linarith
  have hu := (F.block 1 ω).apply_le_norm (FBM.rescale 1 (T*z))
  rw [F.block_rescale zero_lt_one (mul_nonneg hp.le z.2.1) hl,hz] at hu
  have hd := (F.block 1 ω).neg_norm_le_apply (1:I)
  change -‖F.block 1 ω‖ ≤ F.B (1*1) ω at hd
  rw [one_mul] at hd
  refine ⟨hu,?_⟩
  unfold gain
  linarith [rest_bound F hT ω (t := 1) ⟨le_rfl,hT.le⟩]

private lemma tail_term {x L : ℝ} (hl : 0 < L) (hx : L ≤ x) (q : ℕ) :
    2*x ≤ (2/L^q) * x^(q+1) := by
  rw [pow_succ,← mul_assoc,div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ?_ (hl.le.trans hx)
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hx q) (by norm_num)

private lemma path_cap (hT : 1 < T) (hl : 0 < L) (q : ℕ) (ω : F.Ω) :
    gain F T ω ≤ (small F T L).indicator (fun _ ↦ 2*L) ω +
      (2/L^q) * ‖F.block 1 ω‖^(q+1) := by
  have hi : 0 ≤ (small F T L).indicator (fun _ ↦ 2*L) ω :=
    indicator_nonneg (fun _ _ ↦ by positivity) _
  rcases le_or_gt (gain F T ω) 0 with he | he
  · exact he.trans (add_nonneg hi (by positivity))
  obtain ⟨hu,hg⟩ := attained_early F hT ω he
  rcases le_total ‖F.block 1 ω‖ L with hx | hx
  · rw [indicator_of_mem (show ω ∈ small F T L from hu.trans hx)]
    exact (hg.trans (mul_le_mul_of_nonneg_left hx (by norm_num))).trans
      (le_add_of_nonneg_right (by positivity))
  exact (hg.trans (tail_term hl hx q)).trans (le_add_of_nonneg_left hi)

theorem upper (hh : 0 < h) (q : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 < T → ∀ L : ℝ, 1 ≤ L →
      mean F*(T^h-(T-1)^h) ≤ (2*L)*prob F (T/L^(1/h)) + D/L^q := by
  let f := fun ω ↦ ‖F.block 1 ω‖^(q+1)
  have hi : Integrable f F.μ :=
    ((F.block_law 1).memLp (p := ((q+1:ℕ) : ENNReal)) (by simp)).integrable_norm_pow'
  have hf : 0 ≤ ∫ ω, f ω ∂F.μ := integral_nonneg fun _ ↦ by unfold f; positivity
  refine ⟨2*(∫ ω, f ω ∂F.μ),by positivity,?_⟩
  intro T hT L hl
  have hp := zero_lt_one.trans hT
  have hl' := zero_lt_one.trans_le hl
  have hs := small_meas F T L
  have hi₁ := (integrable_const (μ := F.μ) (2*L)).indicator hs
  have hi₂ : Integrable (fun ω ↦ (2/L^q) * f ω) F.μ := hi.const_mul _
  have hx := integral_mono (gain_integrable F hh hT.le) (hi₁.add hi₂)
    (fun ω ↦ path_cap F hT hl' q ω)
  simp only [Pi.add_apply] at hx
  rw [gain_mean F hh hT.le,integral_add hi₁ hi₂,integral_indicator_const _ hs,smul_eq_mul,
    integral_const_mul,small_law F hh hp hl'] at hx
  convert hx using 1
  ring

#print axioms upper
end
end KiwiLean.P4a.Molchan
