module

public import KiwiLean.S0689.Greedy

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

theorem representationCost_erase_eq {A : PositiveWeights} (c : ℕ →₀ ℤ) (i : ℕ) :
    General.representationCost A.coeff (c.erase i) =
      ∑ j ∈ c.support.erase i, A.coeff j * |(c j : ℝ)| := by
  classical
  simp only [General.representationCost_eq_sum_real, Finsupp.support_erase]
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [hji]

theorem weightedSum_erase_eq {p : ℕ → ℤ} (c : ℕ →₀ ℤ) (i : ℕ) :
    General.weightedSum p (c.erase i) = ∑ j ∈ c.support.erase i, c j * p j := by
  classical
  simp only [General.weightedSum, Finsupp.sum, Finsupp.support_erase]
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [hji]

/-- The largest-index step of the finite greedy recovery argument.  The lower
remainder is small, the current total selects precisely the index `i`, and
balanced rounding recovers its prescribed coefficient. -/
theorem greedy_tail_step_bounds {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    {c : ℕ →₀ ℤ} {i n : ℕ} {s R m : ℤ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hi : i ∈ c.support) (hmax : ∀ j ∈ c.support, j ≤ i) (hni : n ≤ i)
    (hR : R = s + ∑ j ∈ c.support.erase i, c j * p j)
    (hm : m = c i * p i + R)
    (hs : |(s : ℝ)| < (p n : ℝ) / 8)
    (hcost : General.representationCost A.coeff c < ε) (hMε : M * ε < 1 / 8) :
    |(R : ℝ)| < (p i : ℝ) / 4 ∧
      (p i : ℝ) ≤ 2 * |(m : ℝ)| ∧
      2 * |(m : ℝ)| < (p (i + 1) : ℝ) ∧
      greedyRound ((m : ℝ) / (p i : ℝ)) = c i := by
  classical
  have hppos : ∀ j, 0 < p j := by
    intro j
    have h := hp.monotone (Nat.zero_le j)
    rw [hp0] at h
    omega
  have hpi : 0 < (p i : ℝ) := by exact_mod_cast hppos i
  have hpi1 : 0 < (p (i + 1) : ℝ) := by exact_mod_cast hppos (i + 1)
  let T := c.support.erase i
  have hT : ∀ j ∈ T, j < i := by
    intro j hj
    have hle := hmax j (Finset.mem_of_mem_erase hj)
    have hne := (Finset.mem_erase.mp hj).1
    omega
  have hcostEq := General.representationCost_eq_add_erase A.coeff c hi
  have hlowerNonneg : 0 ≤ ∑ j ∈ T, A.coeff j * |(c j : ℝ)| := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (A.pos j).le (abs_nonneg _)
  have hcoefNonneg : 0 ≤ A.coeff i * |(c i : ℝ)| :=
    mul_nonneg (A.pos i).le (abs_nonneg _)
  have hlowerLt : (∑ j ∈ T, A.coeff j * |(c j : ℝ)|) < ε := by
    dsimp [T] at *
    linarith
  have hcoefLt : A.coeff i * |(c i : ℝ)| < ε := by
    linarith
  have hsumBound := General.abs_sum_le_mul_cost (p := p) (a := A.coeff) (M := M) (i := i)
    hppos (fun j hj => hratio j i hj) T hT (fun j => c j)
  have hsumLt : |∑ j ∈ T, (c j : ℝ) * (p j : ℝ)| < (M * (p i : ℝ)) * ε :=
    hsumBound.trans_lt (mul_lt_mul_of_pos_left hlowerLt (mul_pos hM hpi))
  have hnp : (p n : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hp.monotone hni
  have hhead : |(s : ℝ)| < (p i : ℝ) / 8 := by linarith
  have hMεi : (M * (p i : ℝ)) * ε < (p i : ℝ) / 8 := by
    calc
      (M * (p i : ℝ)) * ε = (p i : ℝ) * (M * ε) := by ring
      _ < (p i : ℝ) * (1 / 8) := mul_lt_mul_of_pos_left hMε hpi
      _ = (p i : ℝ) / 8 := by ring
  have hRcast : (R : ℝ) = (s : ℝ) + ∑ j ∈ T, (c j : ℝ) * (p j : ℝ) := by
    rw [hR]
    dsimp [T]
    push_cast
    rfl
  have hR4 : |(R : ℝ)| < (p i : ℝ) / 4 := by
    rw [hRcast]
    calc
      |(s : ℝ) + ∑ j ∈ T, (c j : ℝ) * (p j : ℝ)| ≤
          |(s : ℝ)| + |∑ j ∈ T, (c j : ℝ) * (p j : ℝ)| := abs_add_le _ _
      _ < (p i : ℝ) / 8 + (M * (p i : ℝ)) * ε := add_lt_add hhead hsumLt
      _ < (p i : ℝ) / 8 + (p i : ℝ) / 8 := by linarith
      _ = (p i : ℝ) / 4 := by ring
  have hcoefBound : |(c i : ℝ)| * (p i : ℝ) < (M * (p (i + 1) : ℝ)) * ε := by
    calc
      |(c i : ℝ)| * (p i : ℝ) ≤ |(c i : ℝ)| * (M * A.coeff i * (p (i + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hratio i (i + 1) (Nat.lt_succ_self i)) (abs_nonneg _)
      _ = (M * (p (i + 1) : ℝ)) * (A.coeff i * |(c i : ℝ)|) := by ring
      _ < (M * (p (i + 1) : ℝ)) * ε :=
        mul_lt_mul_of_pos_left hcoefLt (mul_pos hM hpi1)
  have hmcast : (m : ℝ) = (c i : ℝ) * (p i : ℝ) + (R : ℝ) := by
    rw [hm]
    push_cast
    rfl
  have hMεi1 : (M * (p (i + 1) : ℝ)) * ε < (p (i + 1) : ℝ) / 8 := by
    calc
      (M * (p (i + 1) : ℝ)) * ε = (p (i + 1) : ℝ) * (M * ε) := by ring
      _ < (p (i + 1) : ℝ) * (1 / 8) := mul_lt_mul_of_pos_left hMε hpi1
      _ = (p (i + 1) : ℝ) / 8 := by ring
  have hpiLt : (p i : ℝ) < (p (i + 1) : ℝ) := by
    exact_mod_cast hp (Nat.lt_succ_self i)
  have hmHalf : |(m : ℝ)| < (p (i + 1) : ℝ) / 2 := by
    have htri : |(m : ℝ)| ≤ |(c i : ℝ)| * (p i : ℝ) + |(R : ℝ)| := by
      rw [hmcast]
      calc
        |(c i : ℝ) * (p i : ℝ) + (R : ℝ)| ≤
            |(c i : ℝ) * (p i : ℝ)| + |(R : ℝ)| := abs_add_le _ _
        _ = |(c i : ℝ)| * (p i : ℝ) + |(R : ℝ)| := by rw [abs_mul, abs_of_pos hpi]
    nlinarith
  have hmThreshold : 2 * |(m : ℝ)| < (p (i + 1) : ℝ) := by linarith
  have hk : c i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hk1 : (1 : ℝ) ≤ |(c i : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hprod : (p i : ℝ) ≤ |(c i : ℝ)| * (p i : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hk1 hpi.le
    simpa using h
  have htriLower := abs_sub_abs_le_abs_sub ((c i : ℝ) * (p i : ℝ)) (-(R : ℝ))
  simp only [abs_neg, sub_neg_eq_add] at htriLower
  rw [abs_mul, abs_of_pos hpi, ← hmcast] at htriLower
  have hmLower : (p i : ℝ) ≤ 2 * |(m : ℝ)| := by linarith
  have hR2 : |(R : ℝ)| < (p i : ℝ) / 2 := by linarith
  have hround : greedyRound ((m : ℝ) / (p i : ℝ)) = c i := by
    rw [hmcast]
    exact greedyRound_eq_of_abs_remainder_lt hpi hR2
  exact ⟨hR4, hmLower, hmThreshold, hround⟩

/-- Full finite tail recovery at a largest support index.  Above the cutoff,
the greedy algorithm reproduces the prescribed tail and then the greedy head. -/
theorem greedyUpTo_add_tail_of_max {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    {c : ℕ →₀ ℤ} {i n N : ℕ} {s : ℤ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hi : i ∈ c.support) (hmax : ∀ j ∈ c.support, j ≤ i)
    (htail : ∀ j ∈ c.support, n ≤ j) (hN : i ≤ N)
    (hs : |(s : ℝ)| < (p n : ℝ) / 8)
    (hcost : General.representationCost A.coeff c < ε) (hMε : M * ε < 1 / 8) :
    greedyUpTo p (s + General.weightedSum p c) N = greedyUpTo p s i + c := by
  classical
  induction i using Nat.strong_induction_on generalizing c N with
  | h i ih =>
      have hppos : ∀ j, 0 < p j := by
        intro j
        have h := hp.monotone (Nat.zero_le j)
        rw [hp0] at h
        omega
      cases i with
      | zero =>
          have hc : c = Finsupp.single 0 (c 0) := by
            ext j
            by_cases hj : j = 0
            · subst j
              simp
            · have hnot : j ∉ c.support := by
                intro h
                have := hmax j h
                omega
              rw [Finsupp.notMem_support_iff.mp hnot]
              simp [hj]
          let d := c.erase 0
          let R := s + General.weightedSum p d
          let m := s + General.weightedSum p c
          have hRdef : R = s + ∑ j ∈ c.support.erase 0, c j * p j := by
            dsimp [R, d]
            rw [weightedSum_erase_eq]
          have hm : m = c 0 * p 0 + R := by
            have hw := General.weightedSum_eq_add_erase p c hi
            dsimp [m, R, d]
            rw [weightedSum_erase_eq, hw]
            ring
          have hstep := greedy_tail_step_bounds (p := p) (A := A) (M := M) (ε := ε)
            (c := c) (i := 0) (n := n) (s := s) (R := R) (m := m)
            hp0 hp hM hratio hi hmax (htail 0 hi) hRdef hm hs hcost hMε
          have hstab : greedyUpTo p m N = greedyUpTo p m 0 :=
            greedyUpTo_eq_of_threshold hp hN (by exact_mod_cast hppos 1) hstep.2.2.1
          have hm0 : m = s + c 0 := by
            dsimp [m]
            conv_lhs => rw [hc]
            rw [General.weightedSum_single_zero hp0]
          change greedyUpTo p m N = greedyUpTo p s 0 + c
          rw [hstab, greedyUpTo, greedyUpTo, hm0, Finsupp.single_add]
          conv_rhs => rw [hc]
      | succ i =>
          let d := c.erase (i + 1)
          let R := s + General.weightedSum p d
          let m := s + General.weightedSum p c
          have hRdef : R = s + ∑ j ∈ c.support.erase (i + 1), c j * p j := by
            dsimp [R, d]
            rw [weightedSum_erase_eq]
          have hm : m = c (i + 1) * p (i + 1) + R := by
            have hw := General.weightedSum_eq_add_erase p c hi
            dsimp [m, R, d]
            rw [weightedSum_erase_eq, hw]
            ring
          have hstep := greedy_tail_step_bounds (p := p) (A := A) (M := M) (ε := ε)
            (c := c) (i := i + 1) (n := n) (s := s) (R := R) (m := m)
            hp0 hp hM hratio hi hmax (htail (i + 1) hi) hRdef hm hs hcost hMε
          have hstab : greedyUpTo p m N = greedyUpTo p m (i + 1) :=
            greedyUpTo_eq_of_threshold hp hN (by exact_mod_cast hppos (i + 2)) hstep.2.2.1
          have hR2 : |(R : ℝ)| < (p (i + 1) : ℝ) / 2 := by
            have h := hstep.1
            have hpos : 0 < (p (i + 1) : ℝ) := by exact_mod_cast hppos (i + 1)
            linarith
          have hpeel := greedyUpTo_succ_eq_single_add_of_remainder
            (p := p) (m := m) (R := R) (k := c (i + 1)) (n := i)
            (by exact_mod_cast hppos (i + 1)) hm hR2
          have hErase : General.representationCost A.coeff d =
              ∑ j ∈ c.support.erase (i + 1), A.coeff j * |(c j : ℝ)| := by
            dsimp [d]
            exact representationCost_erase_eq c (i + 1)
          have hcostD : General.representationCost A.coeff d < ε := by
            have hEq := General.representationCost_eq_add_erase A.coeff c hi
            have hnonneg : 0 ≤ A.coeff (i + 1) * |(c (i + 1) : ℝ)| :=
              mul_nonneg (A.pos (i + 1)).le (abs_nonneg _)
            rw [hErase]
            linarith
          have hdSupport : d.support = c.support.erase (i + 1) := by
            dsimp [d]
            exact Finsupp.support_erase
          by_cases hd : d = 0
          · have hR0 : R = s := by simp [R, hd, General.weightedSum, Finsupp.sum]
            have hrec : greedyUpTo p R i = greedyUpTo p s i := by rw [hR0]
            have hnp : (p n : ℝ) ≤ (p (i + 1) : ℝ) := by
              exact_mod_cast hp.monotone (htail (i + 1) hi)
            have hsThreshold : 2 * |(s : ℝ)| < (p (i + 1) : ℝ) := by
              have hpos : 0 < (p (i + 1) : ℝ) := by exact_mod_cast hppos (i + 1)
              linarith
            have hsStab := greedyUpTo_succ_eq_of_threshold
              (p := p) (m := s) (n := i) (by exact_mod_cast hppos (i + 1)) hsThreshold
            have hc : c = Finsupp.single (i + 1) (c (i + 1)) := by
              have h := Finsupp.single_add_erase (i + 1) c
              change Finsupp.single (i + 1) (c (i + 1)) + d = c at h
              rw [hd, add_zero] at h
              exact h.symm
            change greedyUpTo p m N = greedyUpTo p s (i + 1) + c
            rw [hstab, hpeel, hrec, hsStab]
            conv_rhs => rw [hc]
            abel
          · have hneSupport : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
            let j := d.support.max' hneSupport
            have hjmemD : j ∈ d.support := Finset.max'_mem _ hneSupport
            have hjmemC : j ∈ c.support := by
              have h : j ∈ c.support.erase (i + 1) := by rwa [← hdSupport]
              exact Finset.mem_of_mem_erase h
            have hji : j < i + 1 := by
              have hle := hmax j hjmemC
              have hne : j ≠ i + 1 := by
                have h : j ∈ c.support.erase (i + 1) := by rwa [← hdSupport]
                exact (Finset.mem_erase.mp h).1
              omega
            have hjmax : ∀ k ∈ d.support, k ≤ j := by
              intro k hk
              exact Finset.le_max' _ k hk
            have hditail : ∀ k ∈ d.support, n ≤ k := by
              intro k hk
              apply htail k
              have h : k ∈ c.support.erase (i + 1) := by rwa [← hdSupport]
              exact Finset.mem_of_mem_erase h
            have hnj : n ≤ j := htail j hjmemC
            have hrec := ih j hji (c := d) hjmemD hjmax hditail (N := i) (by omega) hcostD
            have hnp : (p n : ℝ) ≤ (p (j + 1) : ℝ) := by
              exact_mod_cast hp.monotone (hnj.trans (Nat.le_succ j))
            have hsThreshold : 2 * |(s : ℝ)| < (p (j + 1) : ℝ) := by
              have hpos : 0 < (p (j + 1) : ℝ) := by exact_mod_cast hppos (j + 1)
              linarith
            have hsStable := greedyUpTo_eq_of_threshold hp (show j ≤ i + 1 by omega)
              (by exact_mod_cast hppos (j + 1)) hsThreshold
            have hc : Finsupp.single (i + 1) (c (i + 1)) + d = c :=
              Finsupp.single_add_erase (i + 1) c
            change greedyUpTo p R i = greedyUpTo p s j + d at hrec
            change greedyUpTo p m N = greedyUpTo p s (i + 1) + c
            rw [hstab, hpeel, hrec, hsStable]
            conv_rhs => rw [← hc]
            abel

theorem greedyUpTo_head_eq_of_cutoff {p : ℕ → ℤ} {s : ℤ} {n i : ℕ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hni : n ≤ i)
    (hs : |(s : ℝ)| < (p n : ℝ) / 8) :
    greedyUpTo p s i = greedyUpTo p s n := by
  have hppos : ∀ j, 0 < p j := by
    intro j
    have h := hp.monotone (Nat.zero_le j)
    rw [hp0] at h
    omega
  apply greedyUpTo_eq_of_threshold hp hni (by exact_mod_cast hppos (n + 1))
  have hlt : (p n : ℝ) < (p (n + 1) : ℝ) := by
    exact_mod_cast hp (Nat.lt_succ_self n)
  have hpos : 0 < (p (n + 1) : ℝ) := by exact_mod_cast hppos (n + 1)
  linarith

/-- The finite statement used by the continuous greedy section: every finite
tail above the cutoff is recovered exactly, with the greedy head at the cutoff. -/
theorem greedyUpTo_add_tail_of_cutoff {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    {c : ℕ →₀ ℤ} {n N : ℕ} {s : ℤ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (htail : ∀ j ∈ c.support, n ≤ j) (hN : ∀ j ∈ c.support, j ≤ N) (hNn : n ≤ N)
    (hs : |(s : ℝ)| < (p n : ℝ) / 8)
    (hcost : General.representationCost A.coeff c < ε) (hMε : M * ε < 1 / 8) :
    greedyUpTo p (s + General.weightedSum p c) N = greedyUpTo p s n + c := by
  classical
  by_cases hc : c = 0
  · subst c
    have hhead := greedyUpTo_head_eq_of_cutoff hp0 hp hNn hs
    simpa [General.weightedSum, Finsupp.sum] using hhead
  · have hneSupport : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc
    let i := c.support.max' hneSupport
    have hi : i ∈ c.support := Finset.max'_mem _ hneSupport
    have hmax : ∀ j ∈ c.support, j ≤ i := by
      intro j hj
      exact Finset.le_max' _ j hj
    have hrec := greedyUpTo_add_tail_of_max (p := p) (A := A) (M := M) (ε := ε)
      (c := c) (i := i) (n := n) (N := N) (s := s)
      hp0 hp hM hratio hi hmax htail (hN i hi) hs hcost hMε
    have hhead := greedyUpTo_head_eq_of_cutoff hp0 hp (htail i hi) hs
    rwa [hhead] at hrec

#print axioms KiwiLean.S0689.Weighted.greedy_tail_step_bounds
#print axioms KiwiLean.S0689.Weighted.greedyUpTo_add_tail_of_max
#print axioms KiwiLean.S0689.Weighted.greedyUpTo_add_tail_of_cutoff
#print axioms KiwiLean.S0689.Weighted.greedyUpTo_head_eq_of_cutoff

end

end KiwiLean.S0689.Weighted
