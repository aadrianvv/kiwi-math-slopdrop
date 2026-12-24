import KiwiLean.P5d.DisjointBlocks

/-! Exact mean subadditivity for a finite-prefix score on iid letters.
Only the values of the process before the given horizon are used. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    {F : ℕ → (ℕ → E) → ℕ} {X : Ω → ℕ → E} {μ : Measure Ω}
    {k m n : ℕ}

def wordMean (F : ℕ → (ℕ → E) → ℕ) (X : Ω → ℕ → E) (μ : Measure Ω) (n : ℕ) :=
  countMean μ (wordPrefix F X n)

theorem WordScore.bound (h : WordScore F) (n : ℕ) (x : ℕ → E) : F n x ≤ n := by
  induction n with
  | zero => rw [h.start]
  | succ n ih => exact (h.step n x).trans (Nat.succ_le_succ ih)

variable [IsProbabilityMeasure μ]

theorem WordScore.integrable (h : WordScore F) (hx : Measurable X) (m : ℕ) :
    Integrable (fun ω ↦ (F m (X ω):ℝ)) μ :=
  integrable_layers (φ := fun k ↦ (k:ℝ)) _ (fun ω ↦ h.bound m (X ω))
    (fun j ↦ (h.measurable m j).preimage hx) (by simp)

theorem WordScore.mean_pos (h : WordScore F) (hx : Measurable X)
    (hp : ∀ x, 0 < F n x) : 1 ≤ wordMean F X μ n := by
  have hh : (fun _ : Ω ↦ (1:ℝ)) ≤ fun ω ↦ (F n (X ω):ℝ) :=
    fun ω ↦ by
      change (1:ℝ) ≤ (F n (X ω):ℝ)
      exact_mod_cast (show 1 ≤ F n (X ω) from hp _)
  have hi := integral_mono (integrable_const _) (h.integrable (μ := μ) hx n) hh
  rw [integral_const,probReal_univ,one_smul] at hi
  exact hi

theorem WordScore.mean_mono (h : WordScore F) (hx : Measurable X) :
    Monotone (wordMean F X μ) :=
  fun i j hij ↦ integral_mono (h.integrable hx i) (h.integrable hx j)
    (fun ω ↦ Nat.cast_le.mpr (h.mono hij (X ω)))

variable [Zero E]

theorem WordScore.shift_mean (h : WordScore F) (hx : WordIID X μ (k+m)) :
    wordMean F (fun ω ↦ shiftWord k (X ω)) μ m = wordMean F X μ m := by
  have hm : Measurable (fun ω ↦ shiftWord k (X ω)) :=
    measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply (k+i)).comp hx.measurable)
  have he (Y : Ω → ℕ → E) (hy : Measurable Y) :
      wordMean F Y μ m = ∑ i ∈ range m, μ.real {ω | i+1 ≤ F m (Y ω)} := by
    have hh := integral_layers (φ := fun k ↦ (k:ℝ)) μ (fun ω ↦ h.bound m (Y ω))
      (fun j ↦ (h.measurable m j).preimage hy) (by simp)
    simpa only [wordMean,countMean,wordPrefix,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
      mul_one] using hh
  rw [he _ hm,he _ hx.measurable]
  exact sum_congr rfl (fun _ _ ↦ h.window_law hx (le_refl (k+m)) _)

theorem WordScore.mean_add (h : WordScore F) (hx : WordIID X μ (k+m)) :
    wordMean F X μ (k+m) ≤ wordMean F X μ k + wordMean F X μ m := by
  have hm : Measurable (fun ω ↦ shiftWord k (X ω)) :=
    measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply (k+i)).comp hx.measurable)
  have hi := h.integrable (μ := μ) hx.measurable k
  have hj := h.integrable (μ := μ) hm m
  rw [← h.shift_mean hx]
  change (∫ ω, (F (k+m) (X ω):ℝ) ∂μ) ≤
    (∫ ω, (F k (X ω):ℝ) ∂μ) + ∫ ω, (F m (shiftWord k (X ω)):ℝ) ∂μ
  rw [← integral_add hi hj]
  apply integral_mono (h.integrable hx.measurable _) (hi.add hj)
  intro ω
  change (F (k+m) (X ω):ℝ) ≤ (F k (X ω):ℝ) + (F m (shiftWord k (X ω)):ℝ)
  exact_mod_cast h.split k m (X ω)

theorem WordScore.mean_mul (h : WordScore F) (hx : ∀ n, WordIID X μ n) (j m : ℕ) :
    wordMean F X μ (j*m) ≤ j * wordMean F X μ m := by
  induction j with
  | zero => simp [wordMean,countMean,wordPrefix,h.start]
  | succ j ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (h.mean_add (hx (j*m+m))).trans (add_le_add ih le_rfl)

#print axioms WordScore.mean_mul
end
end KiwiLean.P5d
