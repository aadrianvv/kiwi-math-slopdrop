import KiwiLean.Wave51_2ForestSupport.ExactLaw
import Mathlib.Analysis.SpecificLimits.Basic

namespace KiwiLean.Wave51_2
open Filter Topology

theorem choose_ratio_succ (N L d : ℕ) (hN : d < N) (hL : d ≤ L) :
    ((L.choose (d+1) : ℝ) / (N.choose (d+1) : ℝ)) =
    ((L.choose d : ℝ) / (N.choose d : ℝ)) *
      (((L : ℝ)-d) / ((N : ℝ)-d)) := by
  have HN : (N.choose (d+1) : ℝ) * (d+1 : ℝ) = (N.choose d : ℝ) * ((N : ℝ)-d) := by
    have H := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq N d)
    simpa [Nat.cast_sub (le_of_lt hN)] using H
  have HL : (L.choose (d+1) : ℝ) * (d+1 : ℝ) = (L.choose d : ℝ) * ((L : ℝ)-d) := by
    have H := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq L d)
    simpa [Nat.cast_sub hL] using H
  have hDN : (N.choose (d+1) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hD : (N.choose d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hDN' : (N : ℝ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hN))
  field_simp
  linear_combination (N.choose (d+1) : ℝ) * HL - (L.choose (d+1) : ℝ) * HN

theorem fixed_choose_ratio_tendsto_one {ι : Type} {F : Filter ι} (N L : ι → ℕ)
    (hN : Tendsto (fun i => (N i : ℝ)) F atTop)
    (hL : Tendsto (fun i => (L i : ℝ)/(N i : ℝ)) F (𝓝 1)) (d : ℕ) :
    Tendsto (fun i => (L i).choose d / ((N i).choose d : ℝ)) F (𝓝 1) := by
  induction d with
  | zero => simpa only [Nat.choose_zero_right,Nat.cast_one,div_one] using (tendsto_const_nhds : Tendsto (fun _ : ι => (1 : ℝ)) F (𝓝 1))
  | succ d ih =>
    have hsmall : Tendsto (fun i => (d : ℝ)/(N i : ℝ)) F (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hN).const_mul (d : ℝ)
    have hnum := hL.sub hsmall
    have hden := tendsto_const_nhds.sub hsmall (a := (1 : ℝ))
    have ht : Tendsto (fun i => ((L i : ℝ)/(N i : ℝ)-(d : ℝ)/(N i : ℝ)) /
        (1-(d : ℝ)/(N i : ℝ))) F (𝓝 1) := by
      simpa [Pi.div_def] using hnum.div hden (by norm_num)
    have He : ∀ᶠ i in F, (2*(d+1) : ℝ) ≤ (N i : ℝ) := hN.eventually_ge_atTop _
    have Hf : ∀ᶠ i in F, (1/2 : ℝ) < (L i : ℝ)/(N i : ℝ) :=
      hL.eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))
    have HH : ∀ᶠ i in F, ((L i).choose (d+1) : ℝ)/((N i).choose (d+1) : ℝ) =
        ((L i).choose d / ((N i).choose d : ℝ)) *
        (((L i : ℝ)/(N i : ℝ)-(d : ℝ)/(N i : ℝ)) / (1-(d : ℝ)/(N i : ℝ))) := by
      filter_upwards [He,Hf] with i hi hf
      have hp : (0 : ℝ) < N i := by linarith
      have hn : (d : ℝ) < N i := by linarith
      have hl := (lt_div_iff₀ hp).mp hf
      have hdL : d ≤ L i := by
        exact_mod_cast (show (d : ℝ) ≤ L i by linarith)
      rw [choose_ratio_succ _ _ _ (by exact_mod_cast hn) hdL]
      congr 1
      have hnd : (N i : ℝ) - d ≠ 0 := sub_ne_zero.mpr (ne_of_gt hn)
      have hd' : 1 - (d : ℝ)/(N i : ℝ) ≠ 0 := by
        apply ne_of_gt
        rw [sub_pos, div_lt_iff₀ hp, one_mul]
        exact hn
      field_simp
    have H := ih.mul ht
    rw [mul_one] at H
    exact H.congr' (EventuallyEq.symm HH)

/-- Conditional forest probabilities tend to one along any leaf-dominated profiles. -/
theorem one_nonsingleton_tendsto_given_profiles {ι : Type} {F : Filter ι}
    (h : ι → List ℤ) (m : ℕ) (hm : 0 < m)
    (hadm : ∀ᶠ i in F, m < (h i).length ∧ (h i).sum = -(m : ℤ) ∧ ∀ a ∈ h i, -1 ≤ a)
    (hN : Tendsto (fun i => (((h i).length - 1 : ℕ) : ℝ)) F atTop)
    (hL : Tendsto (fun i => ((h i).count (-1) : ℝ) / ((h i).length - 1 : ℕ)) F (𝓝 1)) :
    Tendsto (fun i => (forestPmf (h i) m (m-1) : ℝ)) F (𝓝 1) := by
  have H := fixed_choose_ratio_tendsto_one (fun i => (h i).length-1)
    (fun i => (h i).count (-1)) hN hL (m-1)
  apply H.congr'
  filter_upwards [hadm] with i hi
  rw [one_nonsingleton_probability (h i) m hi.1 hm hi.2.1 hi.2.2]
  push_cast
  rfl

end KiwiLean.Wave51_2
