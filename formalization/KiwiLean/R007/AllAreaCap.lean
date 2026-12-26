import KiwiLean.R007.NormalizerFormula

/-! # An all-integer area cap at a fixed Boltzmann tilt

The microscopic-side contribution can be charged to a translate toward
the mode. This avoids any relation between the target area and the tilt,
even for targets outside the central scale.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real KiwiLean.R007.BlockFourier
open scoped Topology

private theorem left_shift (q : Tilt) (d j L : ℕ) (h : d+j+L ≤ sideMode q) :
    (sideLaw q).real {d} ≤ (sideLaw q).real {d+L} * (q:ℝ)^(2*j*L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have step := left_step q (d+L) j (by omega)
    refine (ih (by omega)).trans ?_
    rw [Nat.mul_succ,pow_add,← Nat.add_assoc,sideLaw_atom,sideLaw_atom]
    apply le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right step (KiwiLean.R007.normalizer_pos _).le)
      (pow_nonneg q.property.1.le _))
    exact le_of_eq (by ring)

private theorem side_series (q : Tilt) :
    HasSum (fun d => (sideLaw q).real {d}) 1 := by
  simp_rw [sideLaw_atom]
  have h := (sideWeight_summable q).hasSum.div_const (normalizer q)
  simpa only [show (∑' d, sideWeight q d) / normalizer q = 1 from
    div_self (KiwiLean.R007.normalizer_pos q).ne'] using h

private theorem atom_by_shift {M : ℝ} (hm : 0 < M) (n N : ℕ) (hp : 0 < N)
    (hlen : ((2*N : ℕ):ℝ) ≤ 1*M) (hmode : 4*N ≤ sideMode (expTilt M hm)) :
    (boltzLaw (expTilt M hm)).real (atArea n) ≤
      reservationConstant 1 / ((N:ℝ)*sqrt N) + exp (-((2*N*N:ℕ):ℝ)/M) := by
  let q := expTilt M hm
  let p (d : ℕ) := (sideLaw q).real {d}
  let c := reservationConstant 1 / ((N:ℝ)*sqrt N)
  let r := exp (-((2*N*N:ℕ):ℝ)/M)
  have hc : 0 ≤ c := div_nonneg (reservationConstant_pos _).le (by positivity)
  have hr : 0 ≤ r := (exp_pos _).le
  have h : HasSum p 1 := side_series q
  have hs : Summable (fun d : ℕ => p (d+N)) :=
    h.summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have up : (∑' d : ℕ, p (d+N)) ≤ 1 := by
    rw [← h.tsum_eq]
    rw [← h.summable.sum_add_tsum_nat_add N]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
  rw [original_side_size_mixture]
  have hj : Summable (fun d => p d * (pairLaw q d).real (sizeFiber n d)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
      (fun _ => mul_le_of_le_one_right measureReal_nonneg measureReal_le_one) h.summable
  refine (hj.tsum_le_tsum (g:=fun d => p d * c + p (d+N) * r)
    ?_ ((h.summable.mul_right c).add (hs.mul_right r))).trans ?_
  · intro d
    rcases le_or_gt (2*N) d with hd|hd
    · exact (mul_le_mul_of_nonneg_left (original_fibre_cap M hm 1 n d N hp hd hlen)
        measureReal_nonneg).trans (le_add_of_nonneg_right (mul_nonneg measureReal_nonneg hr))
    · have he := left_shift q d N N (by unfold q; omega)
      unfold q at he
      rw [expTilt_pow] at he
      exact (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans
        (he.trans (le_add_of_nonneg_left (mul_nonneg measureReal_nonneg hc)))
  · rw [(h.summable.mul_right c).tsum_add (hs.mul_right r),tsum_mul_right,tsum_mul_right,h.tsum_eq,
      one_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left hr up)

theorem all_area_cap : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    originalScale n * (boltzLaw (originalTilt n)).real (atArea k) ≤ C := by
  let a := 16 / min b 1
  have bp : 0 < b := Real.log_pos (by norm_num)
  have dp := lt_min bp zero_lt_one
  have ap : 0 < a := by unfold a; positivity
  have ah : 1 ≤ a := by apply (le_div_iff₀ dp).mpr; linarith [min_le_right b 1]
  refine ⟨reservationConstant 1 * a^2 + 1, by have := reservationConstant_pos 1; positivity, ?_⟩
  have decay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (2/a^2)
    (by positivity)).comp temperature_large
  filter_upwards [temperature_large.eventually_ge_atTop a,
    decay.eventually (gt_mem_nhds zero_lt_one)] with n hn dn
  let M := temperature n
  let N := ⌊M * min b 1 / 8⌋₊
  have hm : 0 < M := temperature_pos _
  have m1 : 1 ≤ M := ah.trans hn
  have big : 16 ≤ M * min b 1 := (div_le_iff₀ dp).mp hn
  have low : M * min b 1 / 8 < (N:ℝ) + 1 := Nat.lt_floor_add_one _
  have high : (N:ℝ) ≤ M * min b 1 / 8 := Nat.floor_le (by positivity)
  have np : 0 < (N:ℝ) := by linarith
  have len : ((2*N:ℕ):ℝ) ≤ 1*M := by
    push_cast
    linarith [mul_le_mul_of_nonneg_left (min_le_right b 1) hm.le]
  have mode : 4*N ≤ sideMode (expTilt M hm) := by
    have h := (abs_lt.mp (durfee_mode_location M hm)).1
    change -1 < _ - M*b at h
    have : 4 * (N:ℝ) ≤ (sideMode (expTilt M hm):ℝ) := by
      linarith [mul_le_mul_of_nonneg_left (min_le_left b 1) hm.le]
    exact_mod_cast this
  have ma : M ≤ a * (N:ℝ) := by
    unfold a
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ dp).mpr (by linarith)
  have ms : sqrt M ≤ a * sqrt (N:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt np.le]
    exact ⟨by positivity, ma.trans (mul_le_mul_of_nonneg_right (by nlinarith) np.le)⟩
  intro k
  refine (mul_le_mul_of_nonneg_left (atom_by_shift hm k N (by exact_mod_cast np) len mode)
    (scale_pos_of_integer n).le).trans ?_
  rw [mul_add]
  apply add_le_add
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    change M * sqrt M * _ ≤ _
    have hl := mul_le_mul ma ms (sqrt_nonneg _) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hl (reservationConstant_pos 1).le]
  · change M * sqrt M * _ ≤ _
    change M^(2:ℝ) * exp (-(2/a^2)*M) < 1 at dn
    rw [Real.rpow_two] at dn
    apply le_trans _ dn.le
    apply mul_le_mul _ _ (exp_pos _).le (sq_nonneg _)
    · rw [sq]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (.inr m1)) hm.le
    · apply exp_le_exp.mpr
      push_cast
      field_simp
      nlinarith only [pow_le_pow_left₀ hm.le ma 2]

#print axioms all_area_cap
end KiwiLean.R007.SideCLT
