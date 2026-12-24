import KiwiLean.R404.TriangularShell

/-! Finite microscopic dyadic shells require no large-scale reservoir
estimate. Their actual finite volume support supplies the uniform
power envelope for every fixed radius and every Bernoulli parameter. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal Classical Real

theorem shellMass_zero_above_box (p : Set.Icc (0:ℝ) 1) {r:ℝ} (hr:0≤r) {n:ℕ}
    (hn : (latticeBox (2*r)).ncard<n) : shellMass p r n = 0 := by
  have E : shellFiber (radialShell clusterRadius r) clusterVolume n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have H := truncatedVolume_eq_on_shell hr hω.1
    have hV : clusterVolume ω=(n:ℕ∞) := hω.2
    rw [hV,ENat.toNat_natCast] at H
    have B := truncatedVolume_le_boxCount (2*r) ω
    have hle : n ≤ (latticeBox (2*r)).ncard := by exact_mod_cast (H.le.trans B)
    exact (not_le_of_gt hn) hle
  unfold shellMass radialShellMass measuredShellMass
  rw [E]; simp

theorem abs_shellMass_le_one (p : Set.Icc (0:ℝ) 1) (r:ℝ) (n:ℕ) : |shellMass p r n|≤1 := by
  have hn : 0≤shellMass p r n := measuredShellMass_nonneg _ _ _ _
  rw [abs_of_nonneg hn]
  calc
    shellMass p r n ≤ (siteLaw p).real univ := measureReal_mono (subset_univ _)
    _=1 := by simp

private theorem local_diff_abs_le_of_pointBound (q : ℕ → ℝ) (j n : ℕ) (C : ℝ)
    (h : ∀ l ≥ n, |q l| ≤ C) : ∀ l ≥ n, |diff j q l| ≤ (2:ℝ)^j*C := by
  induction j with
  | zero => simpa only [diff,pow_zero,one_mul] using h
  | succ j ih =>
    intro l hl
    rw [diff]
    calc
      _ ≤ |diff j q (l+1)|+|diff j q l| := abs_sub _ _
      _ ≤ (2:ℝ)^j*C+2^j*C := add_le_add (ih _ (hl.trans (Nat.le_succ _))) (ih _ hl)
      _ = _ := by rw [pow_succ]; ring

theorem fixed_shell_uniform_power {r:ℝ} (hr:0<r) (j:ℕ) {D:ℝ} (hD:0≤D) :
    ∃ C≥0, ∀ (p : Set.Icc (0:ℝ) 1) (n:ℕ), 2≤n →
      |diff j (shellMass p r) n| ≤ C*r^(-(armExponent+volumeExponent*(1+(j:ℝ))))*min 1 ((r^volumeExponent/(n:ℝ))^D) := by
  let B := (latticeBox (2*r)).ncard
  let m := min 1 ((r^volumeExponent/((B:ℝ)+1))^D)
  let a := r^(-(armExponent+volumeExponent*(1+(j:ℝ))))
  have hm : 0<m := lt_min (by norm_num) (by positivity)
  have ha : 0<a := Real.rpow_pos_of_pos hr _
  let C := (2:ℝ)^j/(a*m)
  have hC : 0≤C := by positivity
  refine ⟨C,hC,?_⟩
  intro p n hn
  by_cases hnB : B<n
  · have Z (l:ℕ) (hl:n≤l) : |shellMass p r l|≤0 := by simp [shellMass_zero_above_box p hr.le (hnB.trans_le hl)]
    have bound := local_diff_abs_le_of_pointBound (shellMass p r) j n 0 Z n le_rfl
    rw [mul_zero] at bound
    exact bound.trans (by positivity)
  · have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hNB : (n:ℝ)≤(B:ℝ)+1 := by exact_mod_cast (show n≤B+1 by omega)
    have ratio : r^volumeExponent/((B:ℝ)+1) ≤ r^volumeExponent/(n:ℝ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hr.le _) hN hNB
    have minBound : m ≤ min 1 ((r^volumeExponent/(n:ℝ))^D) :=
      min_le_min le_rfl (Real.rpow_le_rpow (by positivity) ratio hD)
    have bound := local_diff_abs_le_of_pointBound (shellMass p r) j n 1 (fun l _=>abs_shellMass_le_one p r l) n le_rfl
    rw [mul_one] at bound
    refine bound.trans ?_
    calc
      (2:ℝ)^j = C*a*m := by unfold C; field_simp [ha.ne',hm.ne']
      _ ≤ C*a*min 1 ((r^volumeExponent/(n:ℝ))^D) := mul_le_mul_of_nonneg_left minBound (mul_nonneg hC ha.le)

#print axioms fixed_shell_uniform_power
end KiwiLean.R404.Triangular
end
