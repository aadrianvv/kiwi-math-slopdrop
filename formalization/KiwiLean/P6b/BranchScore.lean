import KiwiLean.P6b.BranchStability
import KiwiLean.P6b.DeletionProfile

/-! A positive normalized score gives the exponential lower bound required
by P6a's stability theorem, with no assumption that the score converges. -/
namespace KiwiLean.P6b.Deletion
open Filter KiwiLean.P6a
open scoped Topology
noncomputable section

/-- Fixed positive prefactors and nonnegative polynomial powers cannot
obstruct the epsilon-slack exponential lower bound. -/
theorem exponential_of_score {n x U : ℕ → ℝ} {C H : ℝ → ℝ} {p α ρ : ℝ}
    (hH : ContinuousAt H p) (hC : ContinuousAt C p) (hp : 0 < C p) (hα : 0 ≤ α)
    (hn : Tendsto n atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hρ : 0 < ρ)
    (hscore : ∀ᶠ j in atTop, ρ ≤ U j / normalizer C H α (n j) (x j)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, Real.exp (n j*(-H p-δ)) ≤ U j := by
  intro δ hδ
  let A := ρ*(C p/2)
  have hA : 0 < A := by unfold A; positivity
  have hh : 0 < δ/2 := by positivity
  have h₁ := (hH.tendsto.comp hx).eventually (gt_mem_nhds (show H p < H p+δ/2 by linarith))
  have h₂ := (hC.tendsto.comp hx).eventually (lt_mem_nhds (show C p/2 < C p by linarith))
  filter_upwards [hscore,h₁,h₂,hn.eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_ge_atTop (-Real.log A/(δ/2)))] with j hs hj hc hj₁ hj₂
  have hc' : C p/2 < C (x j) := hc
  have hx' : H (x j) < H p+δ/2 := hj
  have hn' : 0 < n j := lt_of_lt_of_le zero_lt_one hj₁
  have hn₂ : -Real.log A ≤ n j*(δ/2) := (div_le_iff₀ hh).mp hj₂
  have hcx : 0 < C (x j) := lt_trans (by positivity) hc'
  have hb : 0 < normalizer C H α (n j) (x j) :=
    mul_pos (mul_pos hcx (Real.rpow_pos_of_pos hn' _)) (Real.exp_pos _)
  have hpow : C p/2 ≤ C (x j)*(n j)^α := by
    calc
      _ ≤ C (x j)*1 := by rw [mul_one]; exact hc'.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow hj₁ hα) hcx.le
  calc
    _ ≤ Real.exp (Real.log A + -(n j)*H (x j)) := by
      apply Real.exp_le_exp.mpr
      linarith only [hn₂,mul_lt_mul_of_pos_left hx' hn']
    _ = A * Real.exp (-(n j)*H (x j)) := by rw [Real.exp_add,Real.exp_log hA]
    _ ≤ ρ * normalizer C H α (n j) (x j) := by
      unfold A normalizer
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow
        (Real.exp_pos _).le) hρ.le
    _ ≤ U j := (le_div_iff₀ hb).mp hs

theorem branch_partitions_of_score {H : ℝ → ℝ} {t : ℕ} {p ρ : ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    {I : Type} [Fintype I] [DecidableEq I] (i₀ : I) (hI : Fintype.card I = t+1)
    {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    (hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p))
    (hρ : 0 < ρ)
    (hscore : ∀ᶠ j in atTop, ρ ≤ gridVolume (G j)/graphB t H (G j)) :
    ∃ c : ∀ j, V j → I,
      (∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (branchMass t p i₀ i))) ∧
      Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0) := by
  apply branch_partitions h ht hl hu i₀ hI G hn hx
  exact exponential_of_score (α := (t : ℝ)/2) (U := fun j ↦ gridVolume (G j))
    (profile_strict h ht hl hu).hasDerivAt.continuousAt
    (prefactor_continuous t).continuousAt (prefactor_pos ht hl hu) (by positivity)
    hn hx hρ hscore

#print axioms exponential_of_score
#print axioms branch_partitions_of_score
end
end KiwiLean.P6b.Deletion
