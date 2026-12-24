import KiwiLean.S0005.CutAvoid

/-! S0005. Restrict the successful paths to a bounded initial piece
of positive probability, then prescribe an independent last segment. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

open Filter

private theorem coord_win (a b : ℝ) :
    window coord a b ≤ (inferInstance : MeasurableSpace Curve) :=
  iSup_le (fun x => iSup_le (fun y =>
    ((measurable_pi_apply (X:=fun _ : ℝ => ℂ) x.val).sub (measurable_pi_apply y.val)).comap_le))

private def pathOf (W : ℝ → Ω → ℂ) (ω : Ω) (r : ℝ) := W r ω

private theorem read_history {A : Set Curve} (h : MeasurableSet[window coord 0 (3/4)] A)
    (W : ℝ → Ω → ℂ) : history W 1 ⁻¹' A = pathOf W ⁻¹' A := by
  let m := MeasurableSpace.comap (history coord (3/4)) inferInstance
  have H (s : Icc (0:ℝ) (3/4)) : Measurable[m] (coord s) := by
    have e : coord s = (fun p => history coord (3/4) p s) :=
      funext (fun p => (history_eval s.2 p).symm)
    rw [e]
    exact (measurable_pi_apply (X:=fun _ : ℝ => ℂ) s.val).comp (comap_measurable _)
  have L : window coord 0 (3/4) ≤ m :=
    iSup_le (fun x => iSup_le (fun y => ((H x).sub (H y)).comap_le))
  obtain ⟨B,_,rfl⟩ := L _ h
  have E : history coord (3/4) ∘ history W 1 = history coord (3/4) ∘ pathOf W := by
    funext ω s
    exact history_eval ⟨le_max_left ..,max_le zero_le_one
      ((min_le_left ..).trans (show (3:ℝ)/4 ≤ 1 by norm_num))⟩ ω
  rw [←preimage_comp,E,preimage_comp]

namespace Plan
variable (P : Plan)
variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit mΩ in
theorem frequent_win (W : ℝ → Ω → ℂ) :
    MeasurableSet[window W 0 (3/4)] (P.frequent W) := by
  rw [frequent,limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => P.tries_win W i

theorem frequent_pos (h : Brownian μ W) (g : 1 < P.q μ W * P.B) :
    0 < μ.real (P.frequent W) := by
  have c : 0 < mass μ W calm := tube_pos h 0 0 (by norm_num)
  exact lt_of_lt_of_le (div_pos (sq_pos_of_pos (sq_pos_of_pos c)) (P.spread_pos g))
    (limsup_lower (fun n => win_le h _ _ _ (P.tries_win W n))
      (div_pos (sq_pos_of_pos (sq_pos_of_pos c)) (P.spread_pos g)) (P.tries_lower h g))

omit mΩ in
theorem frequent_history (W : ℝ → Ω → ℂ) :
    history W 1 ⁻¹' P.frequent coord = P.frequent W := by
  rw [read_history (P.frequent_win coord)]
  ext ω
  simp only [frequent,limsup_eq_iInf_iSup_of_nat,mem_preimage]
  change pathOf W ω ∈ (⋂ n, ⋃ i ≥ n, P.tries coord i) ↔ ω ∈ (⋂ n, ⋃ i ≥ n, P.tries W i)
  simp only [mem_iInter,mem_iUnion,tries,trial,pile,layer,option,mem_ofPred_eq,mem_inter_iff,occurs,mem_preimage]
  rfl

theorem bounded_prefix (h : Brownian μ W) (g : 1 < P.q μ W * P.B) :
    ∃ K : ℕ, 0 < μ.real (P.frequent W ∩ occurs W 0 (3/4) (tube 0 0 K)) := by
  simp_rw [pos_real]
  refine restrict_positive (pos_real.mp (P.frequent_pos h g)) _ ?_
  have S := h.segment le_rfl (show (0:ℝ) < 3/4 by norm_num) (by norm_num)
  filter_upwards [S.history_continuous le_rfl] with ω hw _
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuousOn (s:=Icc (0:ℝ) 1))
  obtain ⟨n,hn⟩ := exists_nat_gt C
  refine ⟨n,fun i => ?_⟩
  have z := (hC _ (Ico_subset_Icc_self (grid i).2)).trans hn.le
  simp only [zero_mul,sub_zero]
  exact ⟨(Complex.abs_re_le_norm _).trans z,(Complex.abs_im_le_norm _).trans z⟩

def launch (K a : ℝ) : Set Curve :=
  (P.frequent coord ∩ block 0 (3/4) (tube 0 0 K)) ∩ block (3/4) 1 (tube (6*a) 0 (1/10))

theorem launch_meas (K a : ℝ) : MeasurableSet (P.launch K a) :=
  ((coord_win _ _ _ (P.frequent_win coord)).inter (piece_meas _ _ (tube_meas _ _ _))).inter
    (piece_meas _ _ (tube_meas _ _ _))

theorem launch_pos (h : Brownian μ W) (g : 1 < P.q μ W * P.B) :
    ∃ K : ℕ, 0 < mass μ W (P.launch K (2*K+2)) := by
  obtain ⟨K,hK⟩ := P.bounded_prefix h g
  let a := 2*(K:ℝ)+2
  have A := (P.frequent_win W).inter
    (occurs_meas (W:=W) (show (0:ℝ) ≤ 3/4 by norm_num) (tube_meas 0 0 K))
  have B := occurs_meas (W:=W) (show (3:ℝ)/4 ≤ 1 by norm_num) (tube_meas (6*a) 0 (1/10))
  have J := win_indep h (a:=0) le_rfl le_rfl (show (0:ℝ) ≤ 3/4 by norm_num)
    (show (3:ℝ)/4 < 1 by norm_num) le_rfl
  refine ⟨K,?_⟩
  rw [mass,launch,preimage_inter,preimage_inter,P.frequent_history W,
    occurs_rewrite W le_rfl (by norm_num) (by norm_num),occurs_rewrite W (by norm_num)
      (by norm_num) le_rfl]
  exact (mul_pos hK (show 0 < μ.real (occurs W (3/4) 1 (tube (6*a) 0 (1/10))) by
    rw [occurs_mass h (by norm_num) (by norm_num) le_rfl (tube_meas ..)]
    exact tube_pos h _ _ (by norm_num))).trans_eq (real_indep J A B).symm

end Plan
#print axioms Plan.launch_pos
end KiwiLean.S0005.Cut
