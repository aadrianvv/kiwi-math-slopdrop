import KiwiLean.R404.TriangularShell

/-! R404 §5: the actual dyadic partition of triangular cluster
probabilities, including a separate untruncated terminal shell.
Clusters of radius less than one have volume at most one, so for
n ≥ 2 nothing is dropped. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Function Finset
open scoped ENNReal Real ProbabilityTheory Classical

namespace KiwiLean.R404.Triangular

private theorem mono_pow_two : Monotone (fun k : ℕ => (2 : ℝ≥0∞) ^ k) :=
  pow_right_mono₀ (by norm_num)

private theorem dyadic_intervals_iUnion (N : ℕ) :
    (⋃ k ∈ range N, Ico ((2 : ℝ≥0∞) ^ k) (2 ^ (k+1))) = Ico 1 ((2 : ℝ≥0∞)^N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm, ih]
    exact Ico_union_Ico_eq_Ico (by simpa using mono_pow_two (Nat.zero_le N))
      (mono_pow_two (Nat.le_succ N))

private theorem radialShell_two_pow (k : ℕ) :
    radialShell clusterRadius ((2 : ℝ)^k) =
      clusterRadius ⁻¹' Ico ((2 : ℝ≥0∞)^k) ((2 : ℝ≥0∞)^(k+1)) := by
  ext ω
  simp only [radialShell, mem_ofPred_eq, Set.mem_preimage, Set.mem_Ico, pow_succ]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, mul_comm 2]

private theorem terminalShell_two_pow (N : ℕ) :
    terminalShell clusterRadius ((2 : ℝ)^N) =
      {ω | (2 : ℝ≥0∞)^N ≤ clusterRadius ω ∧ clusterRadius ω ≠ ⊤} := by
  unfold terminalShell
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- Point probabilities q_p(n), including the exact closed-origin convention
at n=0. Infinite clusters are never counted as a finite mass. -/
def pointMass (p : Set.Icc (0 : ℝ) 1) (n : ℕ) : ℝ :=
  (siteLaw p).real {ω | clusterVolume ω = n}

theorem pointMass_eq_sum_shells (p : Set.Icc (0 : ℝ) 1) (N n : ℕ) (hn : 2 ≤ n) :
    pointMass p n = (∑ k ∈ range N, shellMass p ((2 : ℝ)^k) n) +
      lastShellMass p ((2 : ℝ)^N) n := by
  let A := {ω | clusterVolume ω = (n : ℕ∞)}
  let Q := fun k : ℕ => radialShell clusterRadius ((2 : ℝ)^k) ∩ A
  let T := terminalShell clusterRadius ((2 : ℝ)^N) ∩ A
  let B := ⋃ k ∈ range N, Q k
  have hmA : MeasurableSet A := (measurableSet_singleton (n : ℕ∞)).preimage measurable_clusterVolume
  have hmQ (k : ℕ) : MeasurableSet (Q k) :=
    (radialShell_measurable measurable_clusterRadius _).inter hmA
  have hmT : MeasurableSet T :=
    (terminalShell_measurable measurable_clusterRadius _).inter hmA
  have hB : B = (clusterRadius ⁻¹' Ico 1 ((2 : ℝ≥0∞)^N)) ∩ A := by
    unfold B Q
    simp_rw [radialShell_two_pow]
    ext ω
    have hc' : (∃ k ∈ range N, clusterRadius ω ∈ Set.Ico (2^k) (2^(k+1))) ↔
        clusterRadius ω ∈ Set.Ico 1 ((2 : ℝ≥0∞)^N) := by
      rw [← dyadic_intervals_iUnion]
      simp only [Set.mem_iUnion, exists_prop]
    simp only [Set.mem_iUnion, mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨k, hk, hω, ha⟩
      exact ⟨hc'.mp ⟨k, hk, hω⟩, ha⟩
    · rintro ⟨hω, ha⟩
      obtain ⟨k, hk, hω'⟩ := hc'.mpr hω
      exact ⟨k, hk, hω', ha⟩
  have hDisQ : (↑(range N : Finset ℕ) : Set ℕ).PairwiseDisjoint Q := by
    intro i hi j hj hij
    apply Set.disjoint_left.2
    intro ω h₁ h₂
    have e₁ : ω ∈ radialShell clusterRadius ((2 : ℝ)^i) := h₁.1
    have e₂ : ω ∈ radialShell clusterRadius ((2 : ℝ)^j) := h₂.1
    rw [radialShell_two_pow, Set.mem_preimage, Set.mem_Ico] at e₁ e₂
    rcases lt_or_gt_of_ne hij with h | h
    · exact e₁.2.not_ge ((mono_pow_two (Nat.succ_le_of_lt h)).trans e₂.1)
    · exact e₂.2.not_ge ((mono_pow_two (Nat.succ_le_of_lt h)).trans e₁.1)
  have hc : A = B ∪ T := by
    rw [hB, show T = {ω | (2 : ℝ≥0∞)^N ≤ clusterRadius ω ∧ clusterRadius ω ≠ ⊤} ∩ A by
      unfold T; rw [terminalShell_two_pow]]
    ext ω
    constructor
    · intro h
      have hVol : clusterVolume ω = (n : ℕ∞) := h
      have hρ : clusterRadius ω ≠ ⊤ := (finite_radius_iff_finite_volume ω).mpr (by simp [hVol])
      by_cases hlt : clusterRadius ω < (2 : ℝ≥0∞)^N
      · have hlo : 1 ≤ clusterRadius ω := by
          by_contra hneg
          have hv1 := volume_le_one_of_radius_lt_one (lt_of_not_ge hneg)
          rw [hVol] at hv1
          have hnn : n ≤ 1 := by exact_mod_cast hv1
          omega
        exact Or.inl ⟨⟨hlo, hlt⟩, h⟩
      · exact Or.inr ⟨⟨le_of_not_gt hlt, hρ⟩, h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hdis : Disjoint B T := by
    rw [hB]
    apply Set.disjoint_left.2
    intro ω hω hω'
    have hlt : clusterRadius ω < (2 : ℝ≥0∞)^N := hω.1.2
    have hT : ω ∈ terminalShell clusterRadius ((2 : ℝ)^N) := hω'.1
    rw [terminalShell_two_pow] at hT
    have hge : (2 : ℝ≥0∞)^N ≤ clusterRadius ω := hT.1
    exact hlt.not_ge hge
  change (siteLaw p).real A = (∑ k ∈ range N, (siteLaw p).real (Q k)) + (siteLaw p).real T
  rw [hc, measureReal_union hdis hmT (measure_ne_top (siteLaw p) B) (measure_ne_top (siteLaw p) T)]
  change (siteLaw p).real (⋃ k ∈ range N, Q k) + _ = _
  rw [measureReal_biUnion_finset (μ := siteLaw p) hDisQ (fun k _ => hmQ k)
    (fun k _ => measure_ne_top (siteLaw p) (Q k))]

/-- Exact decomposition at every order, ready for the dyadic sum
estimate. No interpolation or asymptotic statement is needed. -/
theorem diff_pointMass_eq_sum_shells (p : Set.Icc (0 : ℝ) 1) (N j n : ℕ) (hn : 2 ≤ n) :
    diff j (pointMass p) n = (∑ k ∈ range N, diff j (shellMass p ((2 : ℝ)^k)) n) +
      diff j (lastShellMass p ((2 : ℝ)^N)) n := by
  induction j generalizing n with
  | zero => exact pointMass_eq_sum_shells p N n hn
  | succ j ih =>
    rw [diff, ih (n+1) (by omega), ih n hn]
    simp_rw [diff, sum_sub_distrib]
    ring

#print axioms pointMass_eq_sum_shells
#print axioms diff_pointMass_eq_sum_shells

end KiwiLean.R404.Triangular
