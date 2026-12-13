import KiwiLean.P5d.SmoothHybrid
import KiwiLean.P5d.SmoothEndpoints
import KiwiLean.P5d.SmoothDeletion

/-! The symmetric local comparison gives an unconditional
finite-depth hybrid bound. All levels are charged with the same
ambient error budget, including the final root. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory Finset KiwiLean.P5d.Haar
noncomputable section

variable {m d k j : ℕ} {P G : ProbabilityMeasure (VectorD d)}

def levelFactor (k : ℕ) := Real.exp (overhead k*((k:ℝ)+1)*(1+k))
def levelTail (k : ℕ) := (2:ℝ)^k * ((1+overhead k)*(3*tail k))

theorem levelFactor_root (k : ℕ) : 1+loss k ≤ levelFactor k := by
  have hh : loss k ≤ overhead k := by
    unfold overhead
    nlinarith only [loss_nonneg k,sq_nonneg (loss k),pow_nonneg (loss_nonneg k) 3]
  have ha : 1 ≤ (k:ℝ)+1 := by simp
  have hb : 1 ≤ 1+(k:ℝ) := by simp
  have hu := overhead_nonneg k
  refine (add_le_add le_rfl (hh.trans ((le_mul_of_one_le_right hu ha).trans
    (le_mul_of_one_le_right (mul_nonneg hu (zero_le_one.trans ha)) hb)))).trans ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem levelFactor_one (k : ℕ) : 1 ≤ levelFactor k :=
  (le_add_of_nonneg_right (loss_nonneg k)).trans (levelFactor_root k)

theorem levelTail_root (k : ℕ) : tail k ≤ levelTail k := by
  have ht := tail_nonneg k
  have hu := overhead_nonneg k
  refine (show tail k ≤ 3*tail k by linarith).trans ?_
  exact (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hu)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))

theorem levelTail_nonneg (k : ℕ) : 0 ≤ levelTail k :=
  (tail_nonneg _).trans (levelTail_root _)

private theorem root_price (hc : Smooth.LocalPrice P G k) (hj : j ≤ k)
    {F : Coeff 0 d → ℝ} (h : Test ((2:ℝ)^k) F) :
    Near (levelFactor k) (levelTail k) (experiment P G k j F) (experiment G G k j F) := by
  let g (x : VectorD d) : Coeff 0 d := fun _ ↦ x
  have hg : Measurable g := measurable_pi_iff.mpr (fun _ ↦ measurable_id)
  have ht : Feed k g := by
    refine ⟨fun _ ↦ 1,⟨univ,?_,by simp⟩,by simp,?_⟩
    · simp [Idx]
    · intro x i
      simp [g]
  have he (A : ProbabilityMeasure (VectorD d)) : experiment A G k j F =
      avg (nodeLaw A j) (blur G k F ∘ g) := by
    have hu := measurePreserving_eval
      (fun _ : Idx 0 ↦ (nodeLaw A j : Measure (VectorD d))) 0
    rw [((h.blur G k).comp hg).avg_map (P := rowLaw (nodeLaw A j) 0)
      (Q := nodeLaw A j) hu]
    apply congrArg (avg (rowLaw (nodeLaw A j) 0))
    funext x
    apply congrArg (blur G k F)
    funext i
    change x i = x 0
    let _ : Unique (Idx 0) := inferInstanceAs (Unique (Fin 1))
    rw [Subsingleton.elim i (0 : Idx 0)]
  have hn := node_near hc hj h hg ht
  rw [← he P,← he G] at hn
  exact hn.mono (levelFactor_root k) (levelTail_root k)
    (zero_le_one.trans (levelFactor_one k)) (tail_nonneg k)
    (experiment_nonneg h _ _ _ _) (experiment_nonneg h _ _ _ _)

private theorem one_level (hc : Smooth.LocalPrice P G k)
    (hg : CenteredLaw (G : Measure (VectorD d))) (hjm : j+(m+1) ≤ k)
    {F : Coeff (m+1) d → ℝ} (h : Priced ((2:ℝ)^k) ((k:ℝ)+1) F) :
    Near (levelFactor k) (levelTail k) (experiment P G k j F)
      (avg (stage P G k j ∅) F) := by
  have hh := overhead_nonneg k
  have ht := tail_nonneg k
  have hm : m ≤ k := by omega
  have hb := h.hybrid hh (by positivity) (show 0 ≤ 3*tail k by positivity)
    (odd_inj (m := m)) (stage P G k j) (stage_edge hc hm (by omega) hg)
  rw [experiment_full h.toTest,show Fintype.card (Idx m) = 2^m from Fintype.card_fin _,
    Nat.cast_pow,Nat.cast_ofNat] at hb
  refine hb.mono ?_ ?_ (zero_le_one.trans (levelFactor_one k)) (by positivity)
    (experiment_nonneg h.toTest _ _ _ _) (h.toTest.avg_nonneg _)
  · refine (tax_bound hh (by positivity) m).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Nat.cast_le.mpr hm)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (by positivity)

theorem experiment_near (hc : Smooth.LocalPrice P G k)
    (hg : CenteredLaw (G : Measure (VectorD d))) {F : Coeff m d → ℝ}
    (hjm : j+m ≤ k) (h : Priced ((2:ℝ)^k) ((k:ℝ)+1) F) :
    Near ((levelFactor k)^(m+1)) (((m:ℝ)+1)*levelTail k)
      (experiment P G k j F) (experiment G G k j F) := by
  induction m generalizing j with
  | zero =>
    simpa only [zero_add,pow_one,Nat.cast_zero,one_mul] using
      root_price hc (j := j) (by omega) h.toTest
  | succ m ih =>
    have h₁ := one_level hc hg hjm h
    have h₂ : Near ((levelFactor k)^(m+1)) (((m:ℝ)+1)*levelTail k)
        (avg (stage P G k j ∅) F) (experiment G G k j F) := by
      rw [← experiment_full h.toTest G G k j,stage_gaussian hg,
        experiment_empty h.toTest,experiment_empty h.toTest]
      exact avg_near _ (empty_test h.toTest P G k j) (empty_test h.toTest G G k j)
        (fun p ↦ ih (j := j+1) (by omega) (h.coarse (p.1 + (k:ℝ)^20 • p.2)))
    have hh := levelFactor_one k
    have ht := levelTail_nonneg k
    rw [pow_succ',Nat.cast_succ,show ((m:ℝ)+1+1)*levelTail k =
      levelTail k + ((m:ℝ)+1)*levelTail k by ring]
    exact h₁.trans h₂ hh (one_le_pow₀ hh) ht (by positivity)

def smoothed (P G : ProbabilityMeasure (VectorD d)) (k : ℕ) (g : ℝ) :=
  avg (rowLaw P k) (blur G k (gain g) ∘ raw d k)

theorem smoothed_near (hc : Smooth.LocalPrice P G k)
    (hg : CenteredLaw (G : Measure (VectorD d))) (g : ℝ) :
    Near ((levelFactor k)^(k+1)) (((k:ℝ)+1)*levelTail k)
      (smoothed P G k g) (smoothed G G k g) := by
  have hh := experiment_near hc hg (j := 0) (by simp : 0+k ≤ k)
    (gain_priced (m := k) (d := d) g)
  simpa only [experiment,nodeLaw_zero,smoothed] using hh

#print axioms experiment_near
#print axioms smoothed_near
end
end KiwiLean.P5d.Hybrid
