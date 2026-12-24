import KiwiLean.P5e.DurationRestart

/-! Uniform displacement bound (2). The stopping clock need not be
independent of the rescaled window. The two exceptional events are
charged separately, using a fixed quantile of the compact-path sup norm. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory KiwiLean.P5d Restart Filter
open scoped NNReal ENNReal Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece}
  {τ : Restart.Path → ℝ≥0∞} {C : ℝ}

theorem piece_cap (B : ProbabilityMeasure Piece) :
    ∃ M : ℝ, 1 ≤ M ∧ (B : Measure Piece).real {w | M < ‖w‖} ≤ 1/32 := by
  let E (n : ℕ) := {w : Piece | (n:ℝ) < ‖w‖}
  have hm (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_lt measurable_const measurable_id.norm
  have ha : Antitone E := by
    intro i j hij w hw
    exact (Nat.cast_le.mpr hij : (i:ℝ) ≤ j).trans_lt hw
  have he : ⋂ n, E n = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨n,hn⟩ := exists_nat_gt ‖w‖
    exact hn.not_ge (show (n:ℝ) < ‖w‖ from Set.mem_iInter.mp hw n).le
  have h := tendsto_measure_iInter_atTop (μ := (B : Measure Piece))
    (fun n ↦ (hm n).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at h
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at hh
  obtain ⟨n,hn,hN⟩ := ((hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32))).and
    (eventually_ge_atTop 1)).exists
  exact ⟨n,by exact_mod_cast hN,hn.le⟩

theorem normWindow_bound {r t : ℝ≥0} (hr : 0 < r) (x : Restart.Path)
    (ht : t ≤ r) (c : Fin 2) : |x t c| ≤ √(r:ℝ) * ‖normWindow r x‖ := by
  have hpos : 0 < (r:ℝ) := hr
  let u : ↥unitInterval := ⟨(t:ℝ)/r,by positivity,(div_le_one hpos).mpr ht⟩
  have he : r*time u = t := by
    apply NNReal.eq
    rw [NNReal.coe_mul,time_coe]
    exact mul_div_cancel₀ _ hpos.ne'
  have hb := (normWindow r x).norm_coe_le_norm u
  rw [normWindow_apply,he,norm_smul,Real.norm_of_nonneg (by positivity)] at hb
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ c).trans ((inv_mul_le_iff₀ (Real.sqrt_pos.mpr hpos)).mp hb)

theorem displacement_cap (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞)
    (hs : ∀ u : ℝ, 1 ≤ u → (Law B).real {x | u < (τ x).toReal} ≤ C / u^(1/3:ℝ)) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ k : ℕ, 0 < k →
      (Law B).real {x | ∃ t ≤ clock τ x k, ∃ c : Fin 2,
        C₀ * (k:ℝ)^(3/2:ℝ) < |x t c|} ≤ 1/16 := by
  obtain ⟨A,hA,hT⟩ := stop_horizon hB ht hf hs (by norm_num : (0:ℝ) < 1/32)
  obtain ⟨M,hM,hW⟩ := piece_cap B
  refine ⟨√(A:ℝ)*M,one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr
    (by exact_mod_cast (show 1 ≤ A from hA))) hM,fun k hk ↦ ?_⟩
  let r : ℝ≥0 := (A:ℝ≥0)*k^3
  have hr : 0 < r := by unfold r; positivity
  have he : (r:ℝ) = (A:ℝ)*k^3 := by simp [r]
  have hsqrt : √(r:ℝ)*M = √(A:ℝ)*M*(k:ℝ)^(3/2:ℝ) := by
    rw [he,Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_eq_rpow ((k:ℝ)^3),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg k)]
    norm_num
    ring
  have hw := (normWindow_law hB hr).measureReal_eq
    (show MeasurableSet {w : Piece | M < ‖w‖} from
      measurableSet_lt measurable_const measurable_id.norm)
  refine (measureReal_mono (μ := Law B) (s₂ :=
    {x | (A:ℝ)*k^3 < (clock τ x k:ℝ)} ∪ {x | M < ‖normWindow r x‖}) ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add (hT k hk) (hw.trans_le hW)).trans
      (by norm_num)))
  rintro x ⟨t,htt,c,hc⟩
  by_cases h : (A:ℝ)*k^3 < (clock τ x k:ℝ)
  · exact Or.inl h
  refine Or.inr (show M < ‖normWindow r x‖ from ?_)
  by_contra! hh
  have hl : clock τ x k ≤ r := (le_of_not_gt h).trans_eq he.symm
  exact hc.not_ge ((normWindow_bound hr x (htt.trans hl) c).trans
    ((mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq hsqrt))

#print axioms displacement_cap
end
end KiwiLean.P5e.Bonus
