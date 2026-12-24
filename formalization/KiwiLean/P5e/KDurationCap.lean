import KiwiLean.P5e.KAnchorGrowth
import KiwiLean.P5e.KDurationClock

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD TubeD _root_.KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

theorem piece_cap (B : ProbabilityMeasure (Piece d)) :
    ∃ M : ℝ, 1 ≤ M ∧ (B : Measure (Piece d)).real {w | M < ‖w‖} ≤ 1/32 := by
  let E (n : ℕ) := {w : Piece d | (n:ℝ) < ‖w‖}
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
  have h := tendsto_measure_iInter_atTop (μ := (B : Measure (Piece d)))
    (fun n ↦ (hm n).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at h
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at hh
  obtain ⟨n,hn,hN⟩ := ((hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32))).and
    (eventually_ge_atTop 1)).exists
  exact ⟨n,by exact_mod_cast hN,hn.le⟩

theorem normWindow_bound {r t : ℝ≥0} (hr : 0 < r) (x : Path d)
    (ht : t ≤ r) : ‖x t‖ ≤ √(r:ℝ) * ‖normWindow r x‖ := by
  have hpos : 0 < (r:ℝ) := hr
  let u : ↥unitInterval := ⟨(t:ℝ)/r,by positivity,(div_le_one hpos).mpr ht⟩
  have he : r*time u = t := by
    apply NNReal.eq
    rw [NNReal.coe_mul,time_coe]
    exact mul_div_cancel₀ _ hpos.ne'
  have hb := (normWindow r x).norm_coe_le_norm u
  rw [normWindow_apply,he,norm_smul,Real.norm_of_nonneg (by positivity)] at hb
  exact (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hpos)).mp hb

theorem cap_and_horizon {Q : Direction d} {p : ℝ} (hg : Greedy Q p)
    (hp : 0 < p) (hp' : p ≤ 1) :
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ UnitCap Q p C₀) ∧ (∃ A : ℝ, 1 ≤ A ∧ Horizon Q p A) := by
  obtain ⟨A,hA,hT⟩ := clock_horizon hg hp hp' (by norm_num : (0:ℝ) < 1/32)
  obtain ⟨M,hM,hW⟩ := piece_cap (standard d)
  have ha := zero_lt_one.trans_le hA
  have hm := zero_lt_one.trans_le hM
  refine ⟨⟨‖toEuclidean d‖*(√A*M),by positivity,?_⟩,
    ⟨A,hA,fun k hk => (hT k hk).trans (by norm_num)⟩⟩
  intro k hk
  let r := (A*(k:ℝ)^(2/p)).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have he : (r:ℝ) = A*(k:ℝ)^(2/p) := Real.coe_toNNReal _ (by positivity)
  have hsqrt : √(r:ℝ)*M = √A*M*(k:ℝ)^(1/p) := by
    rw [he,Real.sqrt_mul ha.le,Real.sqrt_eq_rpow ((k:ℝ)^(2/p)),
      ← Real.rpow_mul (Nat.cast_nonneg k),show (2/p)*(1/2)=1/p by ring]
    ring
  have hw := (normWindow_law (wiener_spec (High.identityMatrix d)) hr).measureReal_eq
    (show MeasurableSet {w : Piece d | M < ‖w‖} from
      measurableSet_lt measurable_const measurable_id.norm)
  refine (measureReal_mono (μ := world d) (s₂ :=
    {x | A*(k:ℝ)^(2/p) < (clock (exitTime Q) x k:ℝ)} ∪
      {x | M < ‖normWindow r x‖}) ?_ (measure_ne_top (world d) _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add (hT k hk) (hw.trans_le hW)).trans
      (by norm_num)))
  rintro x ⟨t,htt,hc⟩
  by_cases h : A*(k:ℝ)^(2/p) < (clock (exitTime Q) x k:ℝ)
  · exact Or.inl h
  refine Or.inr (show M < ‖normWindow r x‖ from ?_)
  by_contra! hh
  have hl : clock (exitTime Q) x k ≤ r := (le_of_not_gt h).trans_eq he.symm
  have hb := (normWindow_bound hr x (htt.trans hl)).trans
    ((mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq hsqrt)
  rw [mul_assoc] at hc
  exact hc.not_ge (((toEuclidean d).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))

#print axioms cap_and_horizon

end
end KiwiLean.P5e.KBonus
