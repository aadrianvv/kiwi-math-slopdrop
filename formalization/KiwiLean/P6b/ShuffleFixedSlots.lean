import KiwiLean.P6b.ShuffleRealization

/-! The exact forcing probability for any fixed number of slots tends
to the corresponding power of the chain's limiting proportion. -/
namespace KiwiLean.P6b.TwoPart
open Filter Finset
open scoped Topology
noncomputable section

theorem fixed_slots_limit {N J : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (hN : Tendsto N atTop atTop)
    (hJ : Tendsto (fun i ↦ (J i:ℝ)/N i) atTop (𝓝 a)) (r : ℕ) :
    Tendsto (fun i ↦ ((J i).choose r : ℝ)/((N i).choose r : ℝ))
      atTop (𝓝 (a^r)) := by
  have hn : Tendsto (fun i ↦ (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hj : Tendsto (fun i ↦ (J i:ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    have ha' : 0 < a/2 := half_pos ha
    filter_upwards [hJ.eventually_const_lt (half_lt_self ha),
      hn.eventually_ge_atTop (b/(a/2)),hN.eventually (eventually_gt_atTop 0)]
      with i hi hb hiN
    have hh := (lt_div_iff₀ (Nat.cast_pos.mpr hiN)).mp hi
    exact ((div_le_iff₀ ha').mp hb).trans (by linarith)
  induction r with
  | zero => simp
  | succ r ih =>
    have hz : Tendsto (fun i ↦ (r:ℝ)/N i) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn
    have ha' := (hJ.sub hz).div ((tendsto_const_nhds (x := (1:ℝ))).sub hz)
      (by simp : (1:ℝ)-0 ≠ 0)
    rw [sub_zero,sub_zero,div_one] at ha'
    have hshift : Tendsto (fun i ↦ ((J i:ℝ)-r)/((N i:ℝ)-r)) atTop (𝓝 a) := by
      refine ha'.congr' ?_
      filter_upwards [hN.eventually (eventually_gt_atTop (r+1))] with i hi
      have hh : (r:ℝ)+1 < N i := by exact_mod_cast hi
      have hn₀ : (N i:ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
      have hr : (N i:ℝ)-(r:ℝ) ≠ 0 := by linarith
      have hr' : 1-(r:ℝ)/N i ≠ 0 := by
        intro he
        have := (div_eq_iff hn₀).mp (show (r:ℝ)/N i = 1 by linarith)
        linarith
      change ((J i:ℝ)/N i-(r:ℝ)/N i)/(1-(r:ℝ)/N i) = _
      field_simp
    have H := ih.mul hshift
    rw [← pow_succ] at H
    refine H.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop (r+1)),
      hj.eventually_ge_atTop (r:ℝ)] with i hi hiJ
    have hn' : 0 < (N i:ℝ)-r := by exact_mod_cast (show 0 < (N i : ℤ)-r by omega)
    have hJ' : r ≤ J i := by exact_mod_cast hiJ
    have hc : (0:ℝ) < (N i).choose r := by exact_mod_cast Nat.choose_pos (show r ≤ N i by omega)
    have hc' : (0:ℝ) < (N i).choose (r+1) := by exact_mod_cast Nat.choose_pos (show r+1 ≤ N i by omega)
    have HJ : ((J i).choose (r+1):ℝ)*((r:ℝ)+1) =
        ((J i).choose r:ℝ)*((J i:ℝ)-r) := by
      simpa only [Nat.cast_mul,Nat.cast_succ,Nat.cast_sub hJ'] using
        congrArg (fun x : ℕ ↦ (x:ℝ)) (Nat.choose_succ_right_eq (J i) r)
    have HN : ((N i).choose (r+1):ℝ)*((r:ℝ)+1) =
        ((N i).choose r:ℝ)*((N i:ℝ)-r) := by
      simpa only [Nat.cast_mul,Nat.cast_succ,Nat.cast_sub (show r ≤ N i by omega)] using
        congrArg (fun x : ℕ ↦ (x:ℝ)) (Nat.choose_succ_right_eq (N i) r)
    change ((J i).choose r:ℝ)/((N i).choose r:ℝ) * (((J i:ℝ)-r)/((N i:ℝ)-r)) =
      ((J i).choose (r+1):ℝ)/((N i).choose (r+1):ℝ)
    rw [← mul_div_mul_comm,← HJ,← HN]
    exact mul_div_mul_right _ _ (by positivity)

#print axioms fixed_slots_limit
end
end KiwiLean.P6b.TwoPart
