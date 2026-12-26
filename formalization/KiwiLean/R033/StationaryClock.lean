import KiwiLean.R033.StationaryPrice

/-! Normalize the logarithmic window at the true even degree. The clock correction tends to log 4. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff



def SechPrefactor (G : PathLaw stationary) (β : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ Tendsto (fun t => exp (β*t) * survival G.samples G.μ t) atTop (𝓝 a)

theorem stationary_clock_shift :
    Tendsto (fun k : ℕ => log ((2*k : ℕ) : ℝ) - (log (terminalScale (2*k)) - log 2))
      atTop (𝓝 (log 4)) := by
  let R := fun k => terminalScale (2*k)
  have grow : Tendsto R atTop atTop := terminalScale_tendsto.comp
    (tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id)
  have tail : Tendsto (fun k => 2 / R k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have shift : Tendsto (fun k : ℕ => (k:ℝ) / R k) atTop (𝓝 1) := by
    have low := tail.const_sub 1
    rw [sub_zero] at low
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds ?_ ?_
    · intro k
      have h : R k ≤ (k:ℝ)+2 := by
        unfold R terminalScale
        exact_mod_cast (show terminalCut (2*k)+2 ≤ k+2 by unfold terminalCut; omega)
      have rp : 0 < R k := by unfold R terminalScale; positivity
      rw [sub_le_iff_le_add,←add_div,one_le_div rp]
      exact h
    intro k
    apply div_le_one_of_le₀ _ (by unfold R terminalScale; positivity)
    unfold R terminalScale
    change (k:ℝ) ≤ (terminalCut (2*k) : ℝ) + 2
    exact_mod_cast (show k ≤ terminalCut (2*k)+2 by unfold terminalCut; omega)
  have lim := (shift.const_mul 4).log (by norm_num)
  rw [mul_one] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have rp : 0 < R k := by unfold R terminalScale; positivity
  have eq : 4*((k:ℝ)/R k) = ((2*k : ℕ) : ℝ)*2/R k := by push_cast; ring
  rw [eq,log_div (by positivity) rp.ne',log_mul (by positivity) (by norm_num)]
  unfold R
  ring

theorem SechPrefactor.even {G : PathLaw stationary} {β : ℝ} (pref : SechPrefactor G β) :
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun k : ℕ => ((2*k : ℕ) : ℝ)^β * stationaryPrice G k)
      atTop (𝓝 b) := by
  obtain ⟨a,ap,tend⟩ := pref
  let T := fun k : ℕ => log (terminalScale (2*k)) - log 2
  have grow : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id
  have big : Tendsto T atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [(tendsto_log_atTop.comp (terminalScale_tendsto.comp grow)).eventually_ge_atTop
      (b+log 2)] with k hk
    exact le_sub_iff_add_le.mpr hk
  refine ⟨_,mul_pos (exp_pos _) ap,
    ((Real.continuous_exp.continuousAt.tendsto.comp (stationary_clock_shift.const_mul β)).mul (tend.comp big)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply,stationaryPrice,T,←mul_assoc,←exp_add]
  rw [rpow_def_of_pos (by positivity)]
  congr 2
  ring

#print axioms SechPrefactor.even
end KiwiLean.R033
