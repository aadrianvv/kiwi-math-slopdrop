import KiwiLean.R404.TriangularClippedMoments

/-! # Finite-volume tails: literal truncation, radius split and Markov -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal
namespace KiwiLean.R404.Triangular

theorem finiteVolume_tail_le_radius_and_moment
    (p : Set.Icc (0 : ℝ) 1) {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (siteLaw p).real {ω | (n : ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≠ ⊤} ≤
      (siteLaw p).real (terminalShell clusterRadius u) +
        (∫ ω, truncatedVolume u ω ^ m ∂siteLaw p) / (n:ℝ)^m := by
  let A : Set Config := terminalShell clusterRadius u
  let B : Set Config := {ω | (n:ℝ)^m ≤ truncatedVolume u ω^m}
  let E : Set Config := {ω | (n : ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≠ ⊤}
  have sub : E ⊆ A ∪ B := by
    intro ω hω
    have hr : clusterRadius ω ≠ ⊤ := (finite_radius_iff_finite_volume ω).mpr hω.2
    by_cases h : ENNReal.ofReal u ≤ clusterRadius ω
    · exact Or.inl ⟨h,hr⟩
    · right
      have hs := originCluster_subset_box_of_radius_le hu (lt_of_not_ge h).le
      have he : (clusterVolume ω).toNat = (originCluster ω ∩ latticeBox u).ncard := by
        unfold clusterVolume
        rw [Set.inter_eq_left.mpr hs, Set.ncard_def]
      have hN := ENat.toNat_le_toNat hω.1 hω.2
      have hN' : n ≤ (originCluster ω ∩ latticeBox u).ncard := by
        simpa [he] using hN
      change (n:ℝ)^m ≤ truncatedVolume u ω^m
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
        unfold truncatedVolume
        exact_mod_cast hN') m
  have hpos : 0 < (n:ℝ)^m := pow_pos (by exact_mod_cast hn) _
  have aux : (siteLaw p).real B ≤
      (∫ ω, truncatedVolume u ω ^ m ∂siteLaw p) / (n:ℝ)^m := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω => pow_nonneg (truncatedVolume_nonneg u ω) m)
      (integrable_truncatedVolume_pow u m (siteLaw p)) ((n:ℝ)^m)
  exact ((measureReal_mono sub (measure_ne_top _ _)).trans (measureReal_union_le A B)).trans
    (add_le_add_right aux _)

/-- The probability of a finite cluster of volume at least n decays like
the stated polynomial once the finite-radius exponential bound is supplied.
One-arm input is needed only below the reference radius T. -/
theorem finiteVolume_tail_le_clipped_power
    (p : Set.Icc (0 : ℝ) 1) {T K C c : ℝ}
    (hT : 1 ≤ T) (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c)
    {n m : ℕ} (hm : 0 < m) (hvol : T^volumeExponent ≤ (n:ℝ))
    (hArm : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ T →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤
        K * (L : ℝ)^(-armExponent))
    (hRad : ∀ u : ℝ, T ≤ u →
      (siteLaw p).real (terminalShell clusterRadius u) ≤
        C * T^(-armExponent) * Real.exp (-(c*(u/T)))) :
    (siteLaw p).real {ω | (n : ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≠ ⊤} ≤
      (C * ((2*m).factorial : ℝ)/c^(2*m) +
        ((volumeArmConstant K*(2:ℝ)^armExponent)^(m+1)*(m:ℝ)^(m+1)*72^m)) *
        T^(-armExponent) * (T^volumeExponent/(n:ℝ))^((m:ℝ)/2) := by
  let d := volumeExponent
  let a := armExponent
  let A := (volumeArmConstant K * (2:ℝ)^a)^(m+1) * (m:ℝ)^(m+1) * 72^m
  let t : ℝ := (n:ℝ)/T^d
  let J := t ^ (1/4:ℝ)
  let F : ℝ := ((2*m).factorial : ℝ)/c^(2*m)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hd0 : 0 < T^d := Real.rpow_pos_of_pos hT0 _
  have hn0 : 0 < (n:ℝ) := hd0.trans_le hvol
  have hn : 0 < n := by exact_mod_cast hn0
  have ht : 1 ≤ t := (le_div_iff₀ hd0).2 (by simpa only [one_mul] using hvol)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have htJ : 1 ≤ J := Real.one_le_rpow ht (by norm_num)
  have hJ0 : 0 < J := zero_lt_one.trans_le htJ
  have hTJ : T ≤ J*T := le_mul_of_one_le_left hT0.le htJ
  have base := finiteVolume_tail_le_radius_and_moment p (show 0 ≤ J*T by positivity) hn m
  have hmoment := integral_truncatedVolume_pow_le_clipped_scale hT htJ hm p hK hArm
  have hradius := hRad (J*T) hTJ
  rw [mul_div_cancel_right₀ _ hT0.ne'] at hradius
  have hpJ : J^(2*m) = t^((m:ℝ)/2) := by
    dsimp [J]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    push_cast
    congr 1
    ring
  have hpow : 0 < (c*J)^(2*m) := by positivity
  have he := Real.pow_div_factorial_le_exp (c*J) (by positivity) (2*m)
  have hfact : 0 < ((2*m).factorial:ℝ) := by exact_mod_cast (2*m).factorial_pos
  have hex : Real.exp (-(c*J)) ≤ F*t^(-(m:ℝ)/2) := by
    rw [Real.exp_neg]
    calc
      _ ≤ ((c*J)^(2*m) / ((2*m).factorial:ℝ))⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).2 he
      _ = _ := by
        dsimp [F]
        rw [inv_div, mul_pow, hpJ, show -(m:ℝ)/2 = -((m:ℝ)/2) by ring, Real.rpow_neg ht0.le]
        field_simp [hc.ne', ne_of_gt (Real.rpow_pos_of_pos ht0 _)]
  have hre : (T^d/(n:ℝ))^((m:ℝ)/2) = t^(-(m:ℝ)/2) := by
    rw [show -(m:ℝ)/2 = -((m:ℝ)/2) by ring]
    dsimp [t]
    rw [Real.rpow_neg_eq_inv_rpow, inv_div]
  have hnorm : (A * J^(2*m) * T^(d*(m:ℝ)-a)) / (n:ℝ)^m =
      A * T^(-a) * t^(-(m:ℝ)/2) := by
    have Hn : (n:ℝ) = t*T^d := (div_mul_cancel₀ _ hd0.ne').symm
    rw [hpJ, Hn, mul_pow, Real.rpow_sub hT0, ← Real.rpow_natCast (T^d),
      ← Real.rpow_mul hT0.le, ← Real.rpow_natCast t]
    have htE : t^((m:ℝ)/2) / t^(m:ℝ) = t^(-(m:ℝ)/2) := by
      rw [← Real.rpow_sub ht0]
      congr 1
      ring
    rw [← htE, Real.rpow_neg hT0.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hT0 a),
      ne_of_gt (Real.rpow_pos_of_pos hT0 (d*(m:ℝ))),
      ne_of_gt (Real.rpow_pos_of_pos ht0 (m:ℝ))]
  refine base.trans ((add_le_add hradius (div_le_div_of_nonneg_right hmoment (by positivity))).trans ?_)
  rw [hnorm, hre]
  exact (add_le_add (mul_le_mul_of_nonneg_left hex (by positivity)) le_rfl).trans_eq (by ring)

theorem lastShell_slice_le_finiteVolume_tail (p : Set.Icc (0 : ℝ) 1) (r : ℝ)
    {n l : ℕ} (hnl : n ≤ l) (L : ℕ) :
    (∑ i ∈ Finset.range L, lastShellMass p r (l+i)) ≤
      (siteLaw p).real {ω | (n : ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≠ ⊤} := by
  let f (i : ℕ) := shellFiber (terminalShell clusterRadius r) clusterVolume (l+i)
  have hd : (↑(Finset.range L) : Set ℕ).PairwiseDisjoint f := by
    intro i _ j _ hij
    exact shellFiber_pairwise _ _ (by omega : l+i ≠ l+j)
  have hf (i : ℕ) : MeasurableSet (f i) :=
    shellFiber_measurable (terminalShell_measurable measurable_clusterRadius r)
      measurable_clusterVolume (l+i)
  change (∑ i ∈ Finset.range L, (siteLaw p).real (f i)) ≤ _
  rw [← measureReal_biUnion_finset hd (fun i _ => hf i) (fun _ _ => measure_ne_top _ _)]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  obtain ⟨i,hi,hw⟩ := Set.mem_iUnion₂.mp hω
  have he : clusterVolume ω = ((l+i : ℕ) : ℕ∞) := hw.2
  rw [Set.mem_ofPred, he]
  exact ⟨by exact_mod_cast (show n ≤ l+i by omega), ENat.natCast_ne_top _⟩

/-- R404 §6: recover the missing terminal-shell minimum from ordinary finite
radius and one-arm tails, together with the two already derived unsuppressed
terminal difference bounds. This theorem uses the actual finite atom masses. -/
theorem terminal_eq9_of_clipped_tail (p : Set.Icc (0 : ℝ) 1)
    {T r K C c U W D : ℝ}
    (hT : 1 ≤ T) (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c)
    (hW : 0 ≤ W) (hD : 0 ≤ D) {j n k : ℕ}
    (hn : 0 < n) (hk0 : 0 < k) (hk : D * ((j+2:ℕ):ℝ) ≤ k)
    (hArm : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ T →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤
        K * (L : ℝ)^(-armExponent))
    (hRad : ∀ u : ℝ, T ≤ u →
      (siteLaw p).real (terminalShell clusterRadius u) ≤
        C * T^(-armExponent) * Real.exp (-(c*(u/T))))
    (lower : |diff j (lastShellMass p r) n| ≤
      U * T^(-armExponent) / (T^volumeExponent) ^ (j+1))
    (higher : ∀ l ≥ n, |diff (j+1) (lastShellMass p r) l| ≤
      W * T^(-armExponent) / (T^volumeExponent) ^ (j+2)) :
    ∃ B ≥ 0, B = max 0 (shellConstant j U W
      (C * ((2*(2*k)).factorial:ℝ)/c^(2*(2*k)) +
        (volumeArmConstant K*(2:ℝ)^armExponent)^(2*k+1)*((2*k:ℕ):ℝ)^(2*k+1)*72^(2*k))) ∧
    |diff j (lastShellMass p r) n| ≤
      B * T^(-armExponent) / (T^volumeExponent) ^ (j+1) *
        min 1 (((T^volumeExponent)/(n:ℝ))^D) := by
  let M := T^volumeExponent
  let a := T^(-armExponent)
  let m := 2*k
  let S := C * ((2*m).factorial:ℝ)/c^(2*m) +
    (volumeArmConstant K*(2:ℝ)^armExponent)^(m+1)*(m:ℝ)^(m+1)*72^m
  let B := max 0 (shellConstant j U W S)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hM : 0 < M := Real.rpow_pos_of_pos hT0 _
  have ha : 0 ≤ a := Real.rpow_nonneg hT0.le _
  have hS : 0 ≤ S := by
    have := (volumeArmConstant_ge_one K).trans' zero_le_one
    dsimp [S]
    positivity
  have hB : 0 ≤ B := le_max_left _ _
  have hb : shellConstant j U W S ≤ B := le_max_right _ _
  refine ⟨B,hB,rfl,?_⟩
  by_cases h : M ≤ (n:ℝ)
  · have actualTail : ∀ l ≥ n, ∀ L, (∑ i ∈ Finset.range L, lastShellMass p r (l+i)) ≤
        S * a * (M/(n:ℝ))^k := by
      intro l hl L
      have hp := finiteVolume_tail_le_clipped_power p hT hK hC hc
        (show 0 < m by dsimp [m]; omega) h hArm hRad
      have hmk : (m:ℝ)/2 = (k:ℝ) := by dsimp [m]; push_cast; ring
      rw [hmk, Real.rpow_natCast] at hp
      exact (lastShell_slice_le_finiteVolume_tail p r hl L).trans hp
    have H := suppressed_diff_of_tail j k n hn hM ha hD hW hS hk
      (fun z => measuredShellMass_nonneg _ _ _ z) lower higher actualTail
    exact H.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb ha) (by positivity))
      (le_min zero_le_one (Real.rpow_nonneg (by positivity) _)))
  · have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
    have hx : 1 ≤ M/(n:ℝ) := (le_div_iff₀ hn0).2 (by simpa using (le_of_not_ge h))
    change _ ≤ B*a/M^(j+1)*min 1 ((M/(n:ℝ))^D)
    rw [min_eq_left (Real.one_le_rpow hx hD),mul_one]
    exact lower.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left U _).trans hb) ha) (by positivity))

#print axioms finiteVolume_tail_le_radius_and_moment
#print axioms finiteVolume_tail_le_clipped_power
#print axioms terminal_eq9_of_clipped_tail

end KiwiLean.R404.Triangular
