import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # R403 §6: a discrete equality test for matched cuts

At matching volume levels the sum of two cut locations is minimal among
all pairs with the same average level. Compare consecutive increments
on a uniform mesh, with a one-step shift. Telescoping and sending the
mesh size to zero shows the two cut functions differ by a constant.
No differentiability or strict concavity theorem is needed.
-/
set_option autoImplicit false

open Set Filter Topology

namespace KiwiLean.R403

private theorem shifted_increment {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f ((s+t)/2) + g ((s+t)/2) ≤ f s + g t) :
    g b - g a ≤ f b - f a := by
  let δ (n : ℕ) := (b-a)/(n+1:ℝ)
  let u (n k : ℕ) := a + (k:ℝ)*δ n
  have hend (n) : u n (n+1) = b := by
    unfold u δ
    rw [Nat.cast_succ,mul_div_cancel₀ _ (show (n:ℝ)+1 ≠ 0 by positivity)]
    ring
  have hstep (n k) : u n (k+1) = u n k + δ n := by
    unfold u
    rw [Nat.cast_succ]
    ring
  have hmem (n k) (hk : k ≤ n+1) : u n k ∈ Icc a b := by
    have hn : 0 ≤ δ n := div_nonneg (sub_nonneg.mpr hab) (by positivity)
    refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hn) a).trans_eq
      (hend n)
  have he (n k : ℕ) (hk : k ≤ n) : g (u n k) - g a ≤ f (u n (k+1)) - f (u n 1) := by
    induction k with
    | zero => simp [u]
    | succ k ih =>
      have hm := h _ (hmem n (k+1+1) (by omega)) _ (hmem n k (by omega))
      have hu : (u n (k+1+1)+u n k)/2 = u n (k+1) := by
        rw [hstep n (k+1),hstep n k]
        ring
      rw [hu] at hm
      linarith [ih (by omega)]
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat (b-a)).comp
      (tendsto_add_atTop_nat 1)
  have h₁ : Tendsto (fun n => u n 1) atTop (𝓝[Icc a b] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => hmem n 1 (by omega)⟩
    simpa [u] using (tendsto_const_nhds (x := a)).add hδ
  have h₂ : Tendsto (fun n => u n n) atTop (𝓝[Icc a b] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => hmem n n (by omega)⟩
    have hx (n) : b - δ n = u n n := by
      have hh := hend n
      rw [hstep] at hh
      linarith
    simpa only [sub_zero,hx] using (tendsto_const_nhds (x := b)).sub hδ
  exact le_of_tendsto_of_tendsto
    (((hg b (right_mem_Icc.mpr hab)).tendsto.comp h₂).sub tendsto_const_nhds)
    (tendsto_const_nhds.sub ((hf a (left_mem_Icc.mpr hab)).tendsto.comp h₁))
    (.of_forall fun n => by simpa only [hend, Function.comp_apply] using he n n le_rfl)

theorem matched_cut_constant {f g : ℝ → ℝ} {R : ℝ}
    (hf : ContinuousOn f (Icc 0 R)) (hg : ContinuousOn g (Icc 0 R))
    (h : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, f ((s+t)/2) + g ((s+t)/2) ≤ f s + g t)
    {z : ℝ} (hz : z ∈ Icc 0 R) : g z - f z = g 0 - f 0 := by
  have hs : Icc 0 z ⊆ Icc 0 R := Icc_subset_Icc_right hz.2
  have h₁ := shifted_increment hz.1 (hf.mono hs) (hg.mono hs)
    (fun s hu t hv => h s (hs hu) t (hs hv))
  have h₂ := shifted_increment hz.1 (hg.mono hs) (hf.mono hs) (by
    intro s hu t hv
    rw [add_comm s,add_comm (g _),add_comm (g s)]
    exact h t (hs hv) s (hs hu))
  linarith

end KiwiLean.R403

