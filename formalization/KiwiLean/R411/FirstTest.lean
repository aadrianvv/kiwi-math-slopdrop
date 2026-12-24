import KiwiLean.R411.ResolventFilter

/-! # The bounded first test in Karlin's endpoint problem

Apply the double resolvent to the order-`n` derivative of the explicit
fundamental solution. The scale derivative realizes the desired endpoint
jet. The real-variable energy identity bounds the function and its
order-`n` derivative uniformly by `1/2` on the half-line.
-/

namespace KiwiLean.R411

open MeasureTheory Set Filter
open scoped Topology

variable {n : ℕ} {r c : Fin n → ℂ} {z : ℝ}

theorem singleFilter_trace (hr : ∀ i, (r i).re < 0)
    (hg : FundamentalSolution n (expFamily r c)) {j : ℕ} (hj : j < n) (hz : 0 < z) :
    (-1)^(j+1) * singleFilter r c z (n+j) 0 = laplaceJet n z j := by
  obtain ⟨h, h0, hs⟩ := hg.modes
  rw [singleFilter_zero hr c hz, ← hs.transform hj hz]
  unfold halfLaplace
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [hs.eq_derivatives (expFamily_step r c) h0 hj hy, mul_left_comm]

theorem singleFilter_initial_energy (hr : ∀ i, (r i).re < 0)
    (hg : FundamentalSolution n (expFamily r c)) (hz : 0 < z) :
    2 * z * filterEnergy n (singleFilter r c z) 0 ≤ 1 := by
  have hn := hg.pos
  have he : filterEnergy n (singleFilter r c z) 0 =
      ∑ j ∈ Finset.range n, z^j / denom n z * laplaceJet n z (n-1-j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [singleFilter_trace hr hg (by omega) hz, singleFilter_zero hr c hz,
      hg.transform_lower hj' hz, hg.transform hz, mul_one_div]
  rw [he, initial_energy hn hz]
  exact sub_le_self _ (by positivity)

theorem doubleFilter_trace (hr : ∀ i, (r i).re < 0)
    (hg : FundamentalSolution n (expFamily r c)) {j : ℕ} (hj : j < n) (hz : 0 < z) :
    (-1)^(j+1) * doubleFilter r c z (n+j) 0 =
      -z * deriv (fun u => laplaceJet n u j) z := by
  have he : (fun u => laplaceJet n u j) =ᶠ[𝓝 z]
      fun u => (-1)^(j+1) * singleFilter r c u (n+j) 0 := by
    filter_upwards [Ioi_mem_nhds hz] with u hu
    exact (singleFilter_trace hr hg hj hu).symm
  have hd : DifferentiableAt ℝ (fun u => singleFilter r c u (n+j) 0) z := by
    have hu := (laplaceJet_differentiableAt n j hz).congr_of_eventuallyEq he.symm
    have ha := hu.const_mul ((-1 : ℝ)^(j+1))
    simpa only [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow] using ha
  rw [he.deriv_eq, deriv_const_mul _ hd, mul_left_comm (-z), singleFilter_scale hr c hz]

private theorem expFamily_iterated (r c : Fin n → ℂ) (k j : ℕ) :
    iteratedDeriv j (expFamily r c k) = expFamily r c (k+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, ← Nat.add_assoc]
    exact funext fun x => (expFamily_step r c (k+j) x).deriv

private theorem expFamily_smooth (r c : Fin n → ℂ) (k : ℕ) :
    ContDiff ℝ n (expFamily r c k) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  constructor
  · intro j _
    rw [expFamily_iterated]
    exact continuous_iff_continuousAt.mpr fun x => (expFamily_step r c (k+j) x).continuousAt
  · intro j _
    rw [expFamily_iterated]
    exact fun x => (expFamily_step r c (k+j) x).differentiableAt

/-- The first test of §5, including the two half-line norm estimates and the
normalized endpoint jet. Only dilation remains to obtain the bound (17). -/
theorem exists_bounded_first_test {n i : ℕ} (hi : i+2 < n) :
    let R := coeff n i / coeff n (i+1)
    let S := coeff n (i+1) / coeff n (i+2)
    ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧ (∀ t : ℝ, 0 ≤ t → |f t| ≤ 1/2) ∧
      (∀ t : ℝ, 0 ≤ t → |iteratedDeriv n f t| ≤ 1/2) ∧
      1.44 * (1 / (1 + S / (2*R)) - 1/3) ≤
        2 * |iteratedDeriv (i+1) f 0| / coeff n (i+1) := by
  have hn : 0 < n := by omega
  let r := fun j : Fin n => stableRoot n j.val
  have hr (j : Fin n) : (r j).re < 0 := stableRoot_re_neg j.isLt
  obtain ⟨c, hg⟩ := exists_expFamily hn
  obtain ⟨h, _, hs, hb⟩ := hg.first_test_bound
  obtain ⟨z, hz, he⟩ := hb i hi
  have hc := coeff_pos (show i + 1 ≤ n by omega)
  have hc' := coeff_pos (show i ≤ n by omega)
  have hz' : 0 < z := lt_trans (by positivity) hz.1
  let X := singleFilter r c z
  let F := doubleFilter r c z
  have hp (t : ℝ) : X (n+n) t = (-1)^(n+1) * X 0 t := by
    simpa only [zero_add, two_mul] using!
      expFamily_period hn (fun j => c j / (z - r j)) 0 t
  have hnorm (t : ℝ) (ht : 0 ≤ t) : |F 0 t| ≤ 1/2 ∧ |F n t| ≤ 1/2 :=
    double_filter_bound (n := n) (X := X) (F := F) hz' (expFamily_step _ _) hp
      (expFamily_decay hr _) (doubleFilter_step hr c hz') (expFamily_decay hr _)
      (singleFilter_initial_energy hr hg hz') ht
  have hiter (j : ℕ) : iteratedDeriv j (F n) = F (n+j) := expFamily_iterated _ _ _ _
  refine ⟨F n, expFamily_smooth _ _ _, fun t ht => (hnorm t ht).2, ?_, ?_⟩
  · intro t ht
    have heq : F (n+n) t = (-1)^(n+1) * F 0 t := by
      simpa only [zero_add, two_mul] using!
        expFamily_period hn (fun j => z * c j / (z - r j)^2) 0 t
    rw [hiter, heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (hnorm t ht).1
  · have hj : i+1 < n := by omega
    rw [hs.first_weight hj hz', ← doubleFilter_trace hr hg hj hz', abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul] at he
    rw [hiter]
    exact he

#print axioms singleFilter_initial_energy
#print axioms doubleFilter_trace
#print axioms exists_bounded_first_test

end KiwiLean.R411
