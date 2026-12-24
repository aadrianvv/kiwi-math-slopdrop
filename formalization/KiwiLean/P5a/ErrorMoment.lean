module

public import KiwiLean.P5a.Grid

/-!
# Second moment of the error at an adaptively chosen profile

Use the simultaneous endpoint bound at equally spaced thresholds. The sum of
the squared shell widths against their tail probabilities telescopes. The
success event only needs to control the errors of the selected transcript.
-/

@[expose] public section

namespace KiwiLean.P5a.Query

open MeasureTheory Finset Real

variable {Ω : Type*} {M : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem shell_integral {f : Ω → ℝ} {d u : ℝ}
    (hf : Measurable f) (hf₀ : ∀ ω, 0 ≤ f ω) (hf₁ : ∀ ω, f ω ≤ u ^ 2) (hd : 0 < d)
    (ht : ∀ n : ℕ, μ.real {ω | (((n : ℝ) + 1) * d) ^ 2 < f ω} ≤ (1 / 4 : ℝ) ^ n) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ 7 * d ^ 2 := by
  have hi : Integrable f μ := by
    apply Integrable.of_bound hf.aestronglyMeasurable (u ^ 2)
    exact ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ _)]; exact hf₁ ω
  refine ⟨hi, ?_⟩
  let A := fun n : ℕ => {ω | (((n : ℝ)+1)*d)^2 < f ω}
  let g := fun n : ℕ => (A n).indicator (fun _ => (2*n+3 : ℝ) * d^2)
  let F := fun n : ℕ => (4*n+6 : ℝ) * (1/4 : ℝ)^n * d^2
  have hm : ∀ n, MeasurableSet (A n) := fun _ => measurableSet_lt measurable_const hf
  have hg : ∀ n, Integrable (g n) μ := fun n => (integrable_const _).indicator (hm n)
  have hgs : ∀ n, (∫ ω, g n ω ∂μ) ≤ F n - F (n+1) := by
    intro n
    unfold g F
    rw [integral_indicator_const _ (hm n), smul_eq_mul, Nat.cast_succ, pow_succ (1/4 : ℝ) n]
    refine (mul_le_mul_of_nonneg_right (ht n) (by positivity)).trans ?_
    linarith only [show 0 ≤ (n + 1/2 : ℝ) * (1/4 : ℝ)^n * d^2 by positivity]
  have hp : ∀ (ω : Ω) (N : ℕ),
      min (f ω) ((((N : ℝ)+1)*d)^2) ≤ d^2 + ∑ n ∈ range N, g n ω := by
    intro ω N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ← add_assoc]
      refine le_trans ?_ (add_le_add_left ih (g N ω))
      by_cases hω : ω ∈ A N
      · have hlt : (((N : ℝ)+1)*d)^2 < f ω := hω
        rw [min_eq_right hlt.le, show g N ω = (2*N+3 : ℝ)*d^2 from
          Set.indicator_of_mem hω _, Nat.cast_succ]
        exact (min_le_right _ _).trans_eq (by ring)
      · have hle : f ω ≤ (((N : ℝ)+1)*d)^2 := le_of_not_gt hω
        rw [min_eq_left hle, show g N ω = 0 from Set.indicator_of_notMem hω _, add_zero]
        exact min_le_left _ _
  obtain ⟨N,hN⟩ := exists_nat_ge (|u| / d)
  have hN' : u^2 ≤ (((N : ℝ)+1)*d)^2 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ ((N : ℝ)+1)*d)]
    exact (div_le_iff₀ hd).mp (by linarith)
  have his := integrable_finsetSum (μ := μ) (range N) (fun i _ => hg i)
  have hle : ∀ ω, f ω ≤ d^2 + ∑ n ∈ range N, g n ω := fun ω => by
    simpa only [min_eq_left ((hf₁ ω).trans hN')] using hp ω N
  refine (integral_mono hi ((integrable_const _).add his) hle).trans ?_
  rw [integral_add' (integrable_const _) his, integral_const, probReal_univ, one_smul,
      integral_finsetSum _ (fun i _ => hg i)]
  have hs := sum_le_sum (s := range N) (fun i _ => hgs i)
  rw [sum_range_sub'] at hs
  have h₀ : F 0 = 6 * d^2 := by simp [F]
  have h₁ : 0 ≤ F N := by unfold F; positivity
  linarith only [hs, h₀, h₁]

private theorem shell_exponential {v a : ℝ} (hv : 0 < v) (ha : 0 < a) (n h : ℕ) :
    let T := 1 + (scanLength h : ℝ)
    let t := ((n : ℝ)+1) * (96 * √(v*T) + 512 * a * T)
    (histories h).card * (2 * exp (-min (t^2 / (18*v)) (t/a) / 128)) ≤ (1/4 : ℝ)^n := by
  intro T t
  have hT : 1 ≤ T := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hcount : ((histories h).card : ℝ) * 2 ≤ exp T := by
    have htwo : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have hcard : ((histories h).card : ℝ) ≤ 2 ^ scanLength h := by
      exact_mod_cast histories_card h
    unfold T
    rw [exp_add, ← mul_one (scanLength h : ℝ), exp_nat_mul, mul_comm]
    exact mul_le_mul htwo (hcard.trans (pow_le_pow_left₀ (by norm_num) htwo _))
      (Nat.cast_nonneg _) (exp_pos _).le
  have hmt : 512 * ((n : ℝ) + 1) * T ≤ min (t^2 / (18*v)) (t/a) := by
    refine le_min ((le_div_iff₀ (by positivity)).mpr ?_) ((le_div_iff₀ ha).mpr ?_)
    · have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ ((n:ℝ)+1) * (96 * √(v*T)))
        (show ((n:ℝ)+1) * (96 * √(v*T)) ≤ t from
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)) 2
      rw [mul_pow, mul_pow (96 : ℝ), sq_sqrt (by positivity)] at h₂
      linarith only [h₂, show 0 ≤ (n:ℝ)*(n+1 : ℝ)*v*T by positivity]
    · unfold t
      linarith only [show 0 ≤ (n+1 : ℝ)*√(v*T) by positivity]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hcount (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine le_trans (b := exp ((n:ℝ)*(-4))) (exp_le_exp.mpr ?_) ?_
  · linarith only [hmt, hT, mul_le_mul_of_nonneg_left hT hn]
  · rw [exp_nat_mul]
    apply pow_le_pow_left₀ (exp_pos _).le
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 4])

private theorem shell_scale {k v a T : ℝ} (hv : 0 ≤ v) (hT : 0 ≤ T) :
    7 * (k + (96 * √(v*T) + 512 * a * T))^2 ≤
      10000000 * (k^2 + v*T + a^2*T^2) := by
  have h := sq_nonneg (k - (96 * √(v*T) + 512 * a * T))
  have h' := sq_nonneg (96 * √(v*T) - 512 * a * T)
  linarith only [h, h', sq_sqrt (mul_nonneg hv hT), sq_nonneg k,
    mul_nonneg hv hT, sq_nonneg (a*T)]

variable {ℱ : Filtration ℕ M} {a k m h i : ℕ} {δ u : ℝ}
    {R : ℕ → Ω → Fin (2*m) → ℕ}

omit [IsProbabilityMeasure μ] in
theorem measurable_chosen_count (hf : FreshForestRows μ ℱ a m R)
    (σ : Ω → Signs) (hσ : ∀ ω, σ ω ∈ histories h)
    (hσm : ∀ s, MeasurableSet {ω | σ ω = s}) (δ u : ℝ) (k i : ℕ) :
    Measurable (fun ω => stoppedCount R (sampledSurvival (σ ω) δ h k) u i ω) := by
  classical
  let g := fun s => stoppedCount R (sampledSurvival s δ h k) u i
  have hg : ∀ s, Measurable (g s) :=
    fun s => (measurable_stoppedCount hf _ u i).mono (ℱ.le _) le_rfl
  have he : (fun ω => g (σ ω) ω) =
      fun ω => ∑ s ∈ histories h, {x | σ x = s}.indicator (g s) ω := by
    funext ω
    simp [Set.indicator_apply, hσ ω]
  change Measurable (fun ω => g (σ ω) ω)
  rw [he]
  exact Finset.measurable_fun_sum _ (fun s _ => (hg s).indicator (hσm s))

omit [IsProbabilityMeasure μ] in
theorem measurable_chosen_error (hf : FreshForestRows μ ℱ a m R)
    (σ : Ω → Signs) (hσ : ∀ ω, σ ω ∈ histories h)
    (hσm : ∀ s, MeasurableSet {ω | σ ω = s}) (δ u : ℝ) (k i : ℕ) :
    Measurable (fun ω => stoppedError R (sampledSurvival (σ ω) δ h k) u i ω) := by
  classical
  have hm : Measurable (fun ω => sampledSurvival (σ ω) δ h k i) := by
    have he : (fun ω => sampledSurvival (σ ω) δ h k i) =
        fun ω => ∑ s ∈ histories h, {x | σ x = s}.indicator
          (fun _ => sampledSurvival s δ h k i) ω := by
      funext ω
      simp [Set.indicator_apply, hσ ω]
    rw [he]
    exact Finset.measurable_fun_sum _ (fun s _ => measurable_const.indicator (hσm s))
  exact ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
    (measurable_chosen_count hf σ hσ hσm δ u k i)).sub (measurable_const.mul hm)

private theorem profile_initial (σ : Signs) (δ : ℝ) (h : ℕ) :
    profile σ δ h 0 = 1 := by
  induction h with
  | zero => simp [profile]
  | succ h ih =>
    simp [profile, ih, bump, tent, left, cell, min_eq_left (width_pos h).le]

/-- The profile may depend on every tree. G can be the success event for the chosen
profile, or any measurable subset of that event. The expectation is unconditional. -/
theorem chosen_error_moment (w : Window k m h δ) (hf : FreshForestRows μ ℱ a m R)
    (ha : 1 ≤ a) (hum : u ≤ m) (σ : Ω → Signs) (hσ : ∀ ω, σ ω ∈ histories h)
    (hσm : ∀ s, MeasurableSet {ω | σ ω = s}) {G : Set Ω} (hG : MeasurableSet G)
    (hgood : ∀ ω ∈ G, ∀ i < k, |stoppedError R (sampledSurvival (σ ω) δ h k) u i ω| ≤ u)
    (hi : i < k) :
    Integrable (G.indicator (fun ω => (stoppedError R (sampledSurvival (σ ω) δ h k) u i ω)^2)) μ ∧
    (∫ ω, G.indicator (fun ω => (stoppedError R (sampledSurvival (σ ω) δ h k) u i ω)^2) ω ∂μ) ≤
      10000000 * ((k:ℝ)^2 + m*a*((k:ℝ)-i)*(1+(scanLength h:ℝ)) +
        (a:ℝ)^2*(1+(scanLength h:ℝ))^2) := by
  let E := fun s => stoppedError R (sampledSurvival s δ h k) u
  let f := G.indicator (fun ω => E (σ ω) i ω ^ 2)
  have hm := w.pos.trans_le w.roots
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hk : 0 < (k:ℝ) := by exact_mod_cast w.pos
  have hi' : (i:ℝ) < k := by exact_mod_cast hi
  let v := m*a*((k:ℝ)-i)
  let T := 1+(scanLength h:ℝ)
  have hv : 0 < v := mul_pos (by positivity) (sub_pos.mpr hi')
  have hT : 0 < T := by unfold T; positivity
  let z := 96 * √(v*T) + 512 * a * T
  let d := (k:ℝ) + z
  have hz : 0 < z := by unfold z; positivity
  have hd : 0 < d := add_pos hk hz
  have hrec (s : Signs) :
      StoppedRecurrence ℱ R (stoppedReserved R (sampledSurvival s δ h k) u)
        (E s) (sampledSurvival s δ h k) k u := by
    refine stoppedCount_recurrence hf (query_survival_grid s w.amplitude.le w.slope k) ?_ ?_ hum
    · simp [sampledSurvival, profile_initial]
    · simp [sampledSurvival, div_self hk.ne', profile_one]
  have hfm : Measurable f :=
    ((measurable_chosen_error hf σ hσ hσm δ u k i).pow_const 2).indicator hG
  have hf₀ : ∀ ω, 0 ≤ f ω := Set.indicator_nonneg (fun _ _ => sq_nonneg _)
  have hf₁ : ∀ ω, f ω ≤ u^2 := by
    intro ω
    unfold f
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]
      exact sq_le_sq.mpr ((hgood ω hω i hi).trans (le_abs_self _))
    · rw [Set.indicator_of_notMem hω]
      exact sq_nonneg _
  have ht : ∀ n : ℕ, μ.real {ω | (((n : ℝ) + 1) * d) ^ 2 < f ω} ≤ (1 / 4 : ℝ) ^ n := by
    intro n
    let t := ((n:ℝ)+1)*z
    have ht₀ : 0 ≤ t := by unfold t; positivity
    have hu := stopped_endpoint_tail hf ha hm (P := histories h) (fun s _ => hrec s) hi ht₀
    rw [show (m:ℝ) * a * (18 * ((k:ℝ)-i)) = 18 * v by unfold v; ring] at hu
    refine le_trans (measureReal_mono ?_ (measure_ne_top μ _))
      (hu.trans (shell_exponential hv ha' n h))
    intro ω hω
    change (((n:ℝ)+1)*d)^2 < f ω at hω
    have hw : ω ∈ G := by
      by_contra hw
      rw [show f ω = 0 from Set.indicator_of_notMem hw _] at hω
      exact (sq_nonneg _).not_gt hω
    refine ⟨σ ω, hσ ω, fun j hj => hgood ω hw j (hj.trans hi), ?_⟩
    unfold f at hω
    rw [Set.indicator_of_mem hw, sq_lt_sq, abs_of_pos (by positivity : 0 < ((n:ℝ)+1)*d)] at hω
    refine le_trans ?_ hω.le
    unfold t d
    linarith only [hi', mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hk.le]
  obtain ⟨hint, hle⟩ := shell_integral hfm hf₀ hf₁ hd ht
  exact ⟨hint, hle.trans (shell_scale hv.le hT.le)⟩

end KiwiLean.P5a.Query
