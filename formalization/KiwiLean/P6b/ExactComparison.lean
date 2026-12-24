import KiwiLean.P6b.ExactEnergy

/-! Numerical equality step. The leading comparison alone forces both
the missing-edge fraction and the integer internal penalty. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.Fibers Finset Filter
open scoped Topology
noncomputable section

variable {N j : ℕ → ℕ} {A L : ℕ → ℝ} {a d p R S ζ : ℝ} {t k l : ℕ}

theorem optimal_limit (hopt : Saturates t p N A)
    (hlim : Tendsto L atTop (𝓝 a)) (hl : ∀ᶠ n in atTop, L n ≤ profileMax t p (N n))
    (hu : ∀ C : ℝ, 1 < C → ∀ ξ : ℝ, 0 < ξ → ∀ᶠ n in atTop, A n ≤ C*S + ξ) :
    a ≤ S := by
  let f (x : ℝ) := (1-x)*a
  let g (x : ℝ) := (1+x)*S+x
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have ht := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have ht' := (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  rw [show f 0 = a by simp [f]] at ht
  rw [show g 0 = S by simp [g]] at ht'
  apply le_of_tendsto_of_tendsto ht ht'
  have h₀ : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have h₁ : ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [h₀,h₁] with x hx hx'
  refine le_of_tendsto (hlim.const_mul (1-x)) ?_
  filter_upwards [hl,hopt _ (sub_lt_self 1 hx),hu _ (lt_add_of_pos_right 1 hx) x hx]
    with n hn hs hb
  exact ((mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hx'.le)).trans hs.le).trans hb

theorem forced_cost (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hopt : Saturates t p N A) (hn : Tendsto N atTop atTop)
    (hd : Tendsto (fun n ↦ (j n:ℝ)-target t p (N n)) atTop (𝓝 d))
    (hd' : 0 ≤ d) (hζ : 0 ≤ ζ)
    (hR : R ≤ Real.exp (-(gamma t p)*d-ζ/largeMass t p))
    (hzero : d = 0 → R = 1 ∧ ζ = 0)
    (hc : ∀ᶠ n in atTop, penalty t p (N n) (j n) ≤ l)
    (hb : ∀ C : ℝ, 1 < C → ∀ ξ : ℝ, 0 < ξ →
      ∀ᶠ n in atTop, A n ≤ C*(R/((k:ℝ)+1)) + ξ) :
    k ≤ ⌈Real.exp (2*gamma t p)⌉₊ ∧ ζ = 0 ∧ k ≤ l := by
  constructor
  · have hh := optimal_limit hopt (tendsto_const_nhds (x := Real.exp (-2*gamma t p)))
      (hn.eventually (profileMax_lower ht hl hu)) hb
    have h₁ := (le_div_iff₀ (by positivity)).mp hh
    obtain ⟨hb',hba,_⟩ := mass_equations ht hl hu
    have h₂ : R ≤ 1 := hR.trans (Real.exp_le_one_iff.mpr (sub_nonpos.mpr
      ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (gamma_pos ht hl hu).le) hd').trans
       (div_nonneg hζ (hb'.trans hba).le))))
    rw [show -2*gamma t p = -(2*gamma t p) by ring,Real.exp_neg,inv_mul_eq_div] at h₁
    have h₃ := (div_le_iff₀ (Real.exp_pos _)).mp (h₁.trans h₂)
    exact Nat.cast_le.mp ((show (k:ℝ) ≤ Real.exp (2*gamma t p) by linarith only [h₃]).trans
      (Nat.le_ceil _))
  show ζ = 0 ∧ k ≤ l
  have hex := (hd.const_mul (-(gamma t p))).rexp
  rcases hd'.eq_or_lt with he|he
  · obtain ⟨hr,hz⟩ := hzero he.symm
    refine ⟨hz,?_⟩
    suffices hh : Real.exp (-(gamma t p)*d)/((l:ℝ)+1) ≤ R/((k:ℝ)+1) by
      rw [← he,mul_zero,Real.exp_zero,hr] at hh
      have h := (div_le_div_iff₀ (by positivity) (by positivity)).mp hh
      simp only [one_mul,add_le_add_iff_right] at h
      exact_mod_cast h
    refine optimal_limit hopt (hex.div_const ((l:ℝ)+1)) ?_ hb
    · filter_upwards [profile_offset_compare ht hl hu hn hd,hc] with n hh' hn'
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (add_le_add (Nat.cast_le.mpr hn') le_rfl)).trans hh'
  · have hh := optimal_limit hopt hex (profile_positive_compare ht hl hu hn hd he) hb
    have h₁ := (le_div_iff₀ (by positivity)).mp hh
    obtain ⟨hb',hba,_⟩ := mass_equations ht hl hu
    have ha := hb'.trans hba
    have h₂ := Real.exp_le_exp.mpr (sub_le_self (-(gamma t p)*d) (div_nonneg hζ ha.le))
    have h₃ := mul_nonneg (Real.exp_pos (-(gamma t p)*d)).le (Nat.cast_nonneg (α := ℝ) k)
    have h₄ : Real.exp (-(gamma t p)*d) ≤ R := by linarith only [h₁,h₃]
    have h₅ := Real.exp_le_exp.mp (h₄.trans hR)
    have hz : ζ = 0 := by
      have hz' : ζ/largeMass t p ≤ 0 := by linarith only [h₅]
      exact le_antisymm (by simpa using (div_le_iff₀ ha).mp hz') hζ
    refine ⟨hz,?_⟩
    have hk : (k:ℝ) ≤ 0 := by
      have hp := Real.exp_pos (-(gamma t p)*d)
      apply le_of_mul_le_mul_left _ hp
      linarith only [h₁,hR,h₂]
    exact (show k ≤ 0 by exact_mod_cast hk).trans (Nat.zero_le _)

#print axioms optimal_limit
#print axioms forced_cost
end
end KiwiLean.P6b.Exact
