import KiwiLean.S0005.CutEscape

/-! # The origin is polar for planar Brownian motion -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set TopologicalSpace
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}
  [IsProbabilityMeasure μ] {a s M : ℝ}

theorem hit_bound (h : Brownian μ W) (hs : 0 < s) (h1 : s ≤ 1) (ha : 0 < a) (ha' : a ≤ 1)
    {S : Set ℝ} (hc : S.Countable) (sub : S ⊆ Icc s 1)
    (hM : M ≤ log (1/a) - 1) :
    μ.real (away W (2*a) S)ᶜ * M ≤ log (2/s) := by
  have p (t : ℝ) : Past W t univ := ⟨univ,MeasurableSet.univ,preimage_univ⟩
  have hb : a ≤ 2-1 := by linarith
  have u := escape_integral h ha hb ⟨hs.le,h1⟩ le_rfl (p s) hc sub (r:=2*a)
    (M:=M) (by rwa [show (2:ℝ)-1 = 1 by norm_num,div_self (by positivity : 2*a ≠ 0)])
  have hbs : a ≤ 2-s := by linarith
  rw [univ_inter,setIntegral_univ,
    integral_sub (integrable_const _) (pot_int ha hbs (h.at_meas s)),
    integral_const,probReal_univ,one_smul] at u
  have e := pot_test h ha hbs le_rfl hs h1 (p 0)
  rw [setIntegral_univ,setIntegral_univ,sub_zero,sub_add_cancel] at e
  have i : ∫ ω, pot a (2-s) (W s ω) ∂μ ≤ log (2/s) := by
    rw [e,← show (∫ _ : Ω, log (2/s) ∂μ) = log (2/s) by simp]
    have b : a+s ≤ 2 := by linarith
    refine integral_mono (pot_int (by positivity) b (h.at_meas 0))
      (integrable_const _) (fun ω => ?_)
    have est := pot_upper (by positivity) b (z:=W 0 ω) (le_refl 0) (by rw [mul_zero]; exact sq_nonneg _)
    rw [add_zero,add_zero] at est
    exact est.trans (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) hs (by linarith)))
  have eq := measureReal_add_measureReal_compl (μ:=μ) (away_meas h (2*a) hc)
  rw [probReal_univ] at eq
  linarith [congrArg (fun x : ℝ => x*M) eq]

theorem no_hit (h : Brownian μ W) (hs : 0 < s) (h1 : s ≤ 1)
    {S : Set ℝ} (hc : S.Countable) (sub : S ⊆ Icc s 1) :
    ∀ᵐ ω ∂μ, ∃ r : ℝ, 0 < r ∧ ω ∈ away W r S := by
  let E := {ω | ¬ ∃ r : ℝ, 0 < r ∧ ω ∈ away W r S}
  rw [ae_iff]
  change μ E = 0
  apply (measureReal_eq_zero_iff (measure_ne_top μ E)).mp
  by_contra ne
  have pos := lt_of_le_of_ne measureReal_nonneg (Ne.symm ne)
  let M := (|log (2/s)|+1)/μ.real E
  have mp : 0 < M := by unfold M; positivity
  let a := exp (-(M+1))
  have ap : 0 < a := exp_pos _
  have al : a ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have e : M ≤ log (1/a) - 1 := by rw [one_div,log_inv]; unfold a; rw [log_exp]; linarith
  have incl : E ⊆ (away W (2*a) S)ᶜ := fun _ bad b => bad ⟨_,by positivity,b⟩
  have g := (mul_le_mul_of_nonneg_right (measureReal_mono incl) mp.le).trans
    (hit_bound h hs h1 ap al hc sub e)
  unfold M at g
  rw [mul_div_cancel₀ _ pos.ne'] at g
  linarith [le_abs_self (log (2/s))]

theorem no_hit_interval (h : Brownian μ W) (hs : 0 < s) (h1 : s ≤ 1) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc s 1, W t ω ≠ 0 := by
  let : Nonempty (Icc s (1:ℝ)) := ⟨s,le_rfl,h1⟩
  let D := denseSeq (Icc s (1:ℝ))
  have sub : range (fun n => (D n : ℝ)) ⊆ Icc s 1 := range_subset_iff.mpr fun n => (D n).2
  filter_upwards [h.continuous,no_hit h hs h1 (countable_range _) sub] with ω hw esc
  obtain ⟨r,rp,b⟩ := esc
  have c : Continuous (fun x : Icc s (1:ℝ) => ‖W x ω‖^2) :=
    (continuousOn_iff_continuous_domRestrict.mp (hw.mono (Icc_subset_Icc hs.le le_rfl))).norm.pow 2
  intro t ht bad
  have l : r ≤ ‖W t ω‖^2 := (denseRange_denseSeq (Icc s (1:ℝ))).induction_on
    (p:=fun x => r ≤ ‖W x ω‖^2) ⟨t,ht⟩ (isClosed_le continuous_const c)
    (fun n => b _ (mem_range_self n))
  simp [bad,rp.not_ge] at l

theorem no_return (h : Brownian μ W) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Ioc (0:ℝ) 1, W t ω ≠ 0 := by
  have each (n : ℕ) := no_hit_interval h
    (show 0 < 1 / ((n:ℝ)+1) by positivity) (one_div_le_one_div_of_le zero_lt_one
      (by simp : (1:ℝ) ≤ n+1) |>.trans (by simp))
  filter_upwards [ae_all_iff.mpr each] with ω hw
  intro t ht
  obtain ⟨n,hlt⟩ := exists_nat_one_div_lt ht.1
  exact hw n t ⟨hlt.le,ht.2⟩

#print axioms hit_bound
#print axioms no_return
end KiwiLean.S0005.Cut
