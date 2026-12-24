import KiwiLean.R229.Unimodal
import Mathlib.Tactic

namespace KiwiLean.R229

/-- The strict unimodal-plateau conclusion for the integer rank sequence of two boxes. -/
def HseqPlateau {r : ℕ} (A B : Fin r → ℕ) : Prop :=
  ∃ m n : ℕ, m ≤ n ∧ n ≤ deg A ∧
    (∀ k, k < m → hseq A B (k : ℤ) < hseq A B ((k + 1 : ℕ) : ℤ)) ∧
    (∀ k, m ≤ k → k < n → hseq A B (k : ℤ) = hseq A B ((k + 1 : ℕ) : ℤ)) ∧
    (∀ k, n ≤ k → k < deg A → hseq A B ((k + 1 : ℕ) : ℤ) < hseq A B (k : ℤ))

variable {r : ℕ}

theorem deg_perm (σ : Equiv.Perm (Fin r)) (V : Fin r → ℕ) :
    deg (fun i => V (σ i)) = deg V := by
  have h := nint_perm σ V
  simp only [nint] at h
  exact_mod_cast h

theorem maxCoord_perm (σ : Equiv.Perm (Fin r)) (V : Fin r → ℕ) :
    maxCoord (fun i => V (σ i)) = maxCoord V := by
  apply le_antisymm
  · apply (maxCoord_le_iff _ _ (maxCoord_nonneg V)).mpr
    intro i
    exact coord_le_maxCoord V (σ i)
  · apply (maxCoord_le_iff V _ (maxCoord_nonneg (fun i => V (σ i)))).mpr
    intro i
    have h := coord_le_maxCoord (fun j => V (σ j)) (σ.symm i)
    simpa using h

theorem supportStart_perm (σ : Equiv.Perm (Fin r)) (V : Fin r → ℕ) :
    supportStart (fun i => V (σ i)) = supportStart V := by
  rw [supportStart, supportStart, nint_perm, maxCoord_perm]

theorem cap_perm (σ : Equiv.Perm (Fin r)) (A B : Fin r → ℕ) :
    cap (fun i => A (σ i)) (fun i => B (σ i)) = fun i => cap A B (σ i) := by
  funext i
  rfl

theorem threshold_perm (σ : Equiv.Perm (Fin r)) (A B : Fin r → ℕ) :
    threshold (fun i => A (σ i)) (fun i => B (σ i)) = threshold A B := by
  rw [threshold, threshold, supportStart_perm, supportStart_perm]

theorem hseq_perm (σ : Equiv.Perm (Fin r)) (A B : Fin r → ℕ) (k : ℤ) :
    hseq (fun i => A (σ i)) (fun i => B (σ i)) k = hseq A B k := by
  rw [hseq, hseq, p_perm σ A, p_perm σ B, cap_perm, p_perm σ (cap A B)]

theorem dropSum_perm (σ : Equiv.Perm (Fin r)) (A B : Fin r → ℕ) (k : ℤ) :
    dropSum (fun i => A (σ i)) (fun i => B (σ i)) k = dropSum A B k := by
  rw [dropSum, dropSum, D_perm σ A, D_perm σ B]

theorem upperResidual_perm (σ : Equiv.Perm (Fin r)) (A B : Fin r → ℕ) (k : ℤ) :
    upperResidual (fun i => A (σ i)) (fun i => B (σ i)) k = upperResidual A B k := by
  rw [upperResidual, upperResidual, dropSum_perm, cap_perm, D_perm σ (cap A B)]

theorem cap_comm (A B : Fin r → ℕ) : cap A B = cap B A := by
  funext i
  exact min_comm _ _

theorem cap_self (A : Fin r → ℕ) : cap A A = A := by
  funext i
  exact min_self _

theorem threshold_comm (A B : Fin r → ℕ) : threshold A B = threshold B A := by
  exact min_comm _ _

theorem hseq_comm (A B : Fin r → ℕ) (k : ℤ) : hseq A B k = hseq B A k := by
  rw [hseq, hseq, cap_comm]
  omega

theorem dropSum_comm (A B : Fin r → ℕ) (k : ℤ) : dropSum A B k = dropSum B A k := by
  rw [dropSum, dropSum]
  omega

theorem upperResidual_comm (A B : Fin r → ℕ) (k : ℤ) :
    upperResidual A B k = upperResidual B A k := by
  rw [upperResidual, upperResidual, cap_comm, dropSum_comm]

theorem deg_eq_of_nint_eq {A B : Fin r → ℕ} (h : nint A = nint B) : deg A = deg B := by
  have h' : (deg A : ℤ) = (deg B : ℤ) := by simpa only [nint] using h
  exact_mod_cast h'

theorem exists_hseq_plateau_perm (σ : Equiv.Perm (Fin r)) (A B : Fin r → ℕ)
    (h : HseqPlateau (fun i => A (σ i)) (fun i => B (σ i))) : HseqPlateau A B := by
  obtain ⟨m, n, hmn, hnE, hlower, hflat, hupper⟩ := h
  refine ⟨m, n, hmn, ?_, ?_, ?_, ?_⟩
  · simpa only [deg_perm] using hnE
  · intro k hk
    simpa only [hseq_perm] using hlower k hk
  · intro k hmk hkn
    simpa only [hseq_perm] using hflat k hmk hkn
  · intro k hnk hke
    have hke' : k < deg (fun i => A (σ i)) := by rwa [deg_perm]
    simpa only [hseq_perm] using hupper k hnk hke'

theorem exists_hseq_plateau_comm {A B : Fin r → ℕ} (hAB : nint A = nint B)
    (h : HseqPlateau B A) : HseqPlateau A B := by
  obtain ⟨m, n, hmn, hnE, hlower, hflat, hupper⟩ := h
  have hdeg := deg_eq_of_nint_eq hAB
  refine ⟨m, n, hmn, ?_, ?_, ?_, ?_⟩
  · rwa [hdeg]
  · intro k hk
    simpa only [hseq_comm A B] using hlower k hk
  · intro k hmk hkn
    simpa only [hseq_comm A B] using hflat k hmk hkn
  · intro k hnk hke
    have hke' : k < deg B := by rwa [← hdeg]
    simpa only [hseq_comm A B] using hupper k hnk hke'

theorem tailLaws_hseq_of_no_gap {A B : Fin r → ℕ} (hAB : nint A = nint B)
    (hgap : threshold A B ≤ nint A - threshold A B) :
    TailLaws (fun k : ℕ => hseq A B (k : ℤ)) (deg A) := by
  constructor
  · intro k ℓ hkℓ hℓE hstep
    simp only [Nat.cast_add, Nat.cast_one] at hstep ⊢
    by_cases hkLower : (k : ℤ) < nint A - threshold A B
    · have hs := hseq_strict_lower_of_lt_threshold hAB
        (by exact_mod_cast (Nat.zero_le k)) hkLower
      omega
    · exact nonincreasing_tail_of_upper hAB (k := (k : ℤ)) (ℓ := (ℓ : ℤ)) (by omega)
        (by exact_mod_cast hkℓ) (by simp only [nint]; exact_mod_cast hℓE) hstep
  · intro k ℓ hkℓ hℓE hstep
    simp only [Nat.cast_add, Nat.cast_one] at hstep ⊢
    by_cases hkLower : (k : ℤ) < nint A - threshold A B
    · have hs := hseq_strict_lower_of_lt_threshold hAB
        (by exact_mod_cast (Nat.zero_le k)) hkLower
      omega
    · exact strict_tail_of_upper hAB (k := (k : ℤ)) (ℓ := (ℓ : ℤ)) (by omega)
        (by exact_mod_cast hkℓ) (by simp only [nint]; exact_mod_cast hℓE) hstep

theorem exists_hseq_plateau_of_no_gap {A B : Fin r → ℕ} (hAB : nint A = nint B)
    (hgap : threshold A B ≤ nint A - threshold A B) : HseqPlateau A B :=
  exists_unimodal_plateau (tailLaws_hseq_of_no_gap hAB hgap)

theorem exists_coord_eq_maxCoord {r : ℕ} [Nonempty (Fin r)] (V : Fin r → ℕ) :
    ∃ i : Fin r, (V i : ℤ) = maxCoord V := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun i => (V i : ℤ)) Finset.univ_nonempty
  refine ⟨i, le_antisymm (coord_le_maxCoord V i) ?_⟩
  apply (maxCoord_le_iff V (V i : ℤ) (by positivity)).mpr
  intro j
  exact hi j (Finset.mem_univ j)

theorem unique_maxCoord_of_threshold_le {A B : Fin r → ℕ} {i : Fin r}
    (hi : (A i : ℤ) = maxCoord A) (hmax : threshold A B ≤ maxCoord A)
    (hgap : nint A - threshold A B < threshold A B) :
    ∀ k, k ≠ i → A k < A i := by
  intro k hki
  by_contra! hle
  have hco := coord_le_otherSum_of_ne (V := A) (i := i) (j := k) hki
  have hs := otherSum_add_head A i
  have hAi : threshold A B ≤ (A i : ℤ) := by rwa [hi]
  omega

theorem exists_hseq_plateau_shared_at {r : ℕ} {A B : Fin (r + 1) → ℕ} {i : Fin (r + 1)}
    (hAB : nint A = nint B) (hAi : threshold A B ≤ (A i : ℤ))
    (hBi : threshold A B ≤ (B i : ℤ))
    (hAunique : ∀ k, k ≠ i → A k < A i) (hBunique : ∀ k, k ≠ i → B k < B i)
    (hgap : nint A - threshold A B < threshold A B)
    (hhead : (A i : ℤ) = threshold A B) : HseqPlateau A B := by
  classical
  let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 i
  let R : Fin r → ℕ := fun j => A (σ j.succ)
  let S : Fin r → ℕ := fun j => B (σ j.succ)
  have hσ0 : σ 0 = i := by simp [σ]
  have hσne : ∀ j : Fin r, σ j.succ ≠ i := by
    intro j hj
    have hj' : Equiv.swap 0 i j.succ = i := by simpa only [σ] using hj
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hj'
    exact Fin.succ_ne_zero j hj'
  have eA : (fun j => A (σ j)) = Fin.cons (A i) R := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · show A (σ 0) = A i
      rw [hσ0]
    · rfl
  have eB : (fun j => B (σ j)) = Fin.cons (B i) S := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · show B (σ 0) = B i
      rw [hσ0]
    · rfl
  have hAB' : nint (Fin.cons (A i) R) = nint (Fin.cons (B i) S) := by
    rw [← eA, ← eB, nint_perm σ A, nint_perm σ B]
    exact hAB
  have htailA : ∀ j, R j < A i := by
    intro j
    exact hAunique (σ j.succ) (hσne j)
  have htailB : ∀ j, S j < B i := by
    intro j
    exact hBunique (σ j.succ) (hσne j)
  have hbA' : threshold (Fin.cons (A i) R) (Fin.cons (B i) S) ≤ (A i : ℤ) := by
    rw [← eA, ← eB, threshold_perm σ A B]
    exact hAi
  have hbB' : threshold (Fin.cons (A i) R) (Fin.cons (B i) S) ≤ (B i : ℤ) := by
    rw [← eA, ← eB, threshold_perm σ A B]
    exact hBi
  have hgap' : nint (Fin.cons (A i) R) - threshold (Fin.cons (A i) R) (Fin.cons (B i) S) <
      threshold (Fin.cons (A i) R) (Fin.cons (B i) S) := by
    rw [← eA, ← eB, nint_perm σ A, threshold_perm σ A B]
    exact hgap
  have hhead' : (A i : ℤ) = threshold (Fin.cons (A i) R) (Fin.cons (B i) S) := by
    rw [← eA, ← eB, threshold_perm σ A B]
    exact hhead
  have hp := exists_hseq_plateau_of_shared_head hAB' htailA htailB hbA' hbB' hgap' hhead'
  rw [← eA, ← eB] at hp
  exact exists_hseq_plateau_perm σ A B hp

/-- Every pair of distinct type-two generators of equal degree has the strict unimodal-plateau
shape for its integer inclusion--exclusion rank sequence. -/
theorem exists_hseq_plateau {r : ℕ} {A B : Fin r → ℕ}
    (hAB : nint A = nint B) (hC : nint (cap A B) < nint A) : HseqPlateau A B := by
  by_cases hgap : nint A - threshold A B < threshold A B
  · cases r with
    | zero =>
        have hEq : A = B := Subsingleton.elim _ _
        subst B
        rw [cap_self] at hC
        exact (lt_irrefl _ hC).elim
    | succ r =>
        by_cases hmaxA : maxCoord A < threshold A B
        · exact exists_hseq_plateau_of_odd hAB hC hmaxA hgap
        by_cases hmaxB : maxCoord B < threshold A B
        · have hC' : nint (cap B A) < nint B := by
            rw [cap_comm B A, ← hAB]
            exact hC
          have hmaxB' : maxCoord B < threshold B A := by
            simpa only [threshold_comm B A] using hmaxB
          have hgap' : nint B - threshold B A < threshold B A := by
            rw [threshold_comm B A, ← hAB]
            exact hgap
          have hp := exists_hseq_plateau_of_odd (A := B) (B := A) hAB.symm hC' hmaxB' hgap'
          exact exists_hseq_plateau_comm hAB hp
        have hmaxA' : threshold A B ≤ maxCoord A := le_of_not_gt hmaxA
        have hmaxB' : threshold A B ≤ maxCoord B := le_of_not_gt hmaxB
        obtain ⟨i, hi⟩ := exists_coord_eq_maxCoord A
        obtain ⟨j, hj⟩ := exists_coord_eq_maxCoord B
        have hAi : threshold A B ≤ (A i : ℤ) := by rwa [hi]
        have hBj : threshold A B ≤ (B j : ℤ) := by rwa [hj]
        have hAunique : ∀ k, k ≠ i → A k < A i :=
          unique_maxCoord_of_threshold_le hi hmaxA' hgap
        have hgapB : nint B - threshold B A < threshold B A := by
          rw [threshold_comm B A, ← hAB]
          exact hgap
        have hBunique : ∀ k, k ≠ j → B k < B j := by
          apply unique_maxCoord_of_threshold_le (A := B) (B := A) hj
          · simpa only [threshold_comm B A] using hmaxB'
          · exact hgapB
        by_cases hij : i = j
        · subst j
          by_cases hsup : supportStart A ≤ supportStart B
          · have hth : threshold A B = supportStart A := min_eq_left hsup
            have hcoordLe : maxCoord A ≤ threshold A B := by
              rw [hth, supportStart]
              exact le_max_right _ _
            have hhead : (A i : ℤ) = threshold A B := by
              rw [hi]
              exact le_antisymm hcoordLe hmaxA'
            exact exists_hseq_plateau_shared_at hAB hAi hBj hAunique hBunique hgap hhead
          · have hsup' : supportStart B ≤ supportStart A := le_of_not_ge hsup
            have hth : threshold A B = supportStart B := min_eq_right hsup'
            have hcoordLe : maxCoord B ≤ threshold A B := by
              rw [hth, supportStart]
              exact le_max_right _ _
            have hheadB : (B i : ℤ) = threshold A B := by
              rw [hj]
              exact le_antisymm hcoordLe hmaxB'
            have hp : HseqPlateau B A := by
              apply exists_hseq_plateau_shared_at (A := B) (B := A) (i := i) hAB.symm
              · simpa only [threshold_comm B A] using hBj
              · simpa only [threshold_comm B A] using hAi
              · exact hBunique
              · exact hAunique
              · exact hgapB
              · simpa only [threshold_comm B A] using hheadB
            exact exists_hseq_plateau_comm hAB hp
        · exact exists_hseq_plateau_of_distinct
            { hAB := hAB, hij := hij, hAi := hAi, hBj := hBj
              hAunique := hAunique, hBunique := hBunique, hgap := hgap }
  · exact exists_hseq_plateau_of_no_gap hAB (le_of_not_gt hgap)

theorem rank_mono {V W : Fin r → ℕ} (h : ∀ i, V i ≤ W i) (k : ℕ) :
    rank V k ≤ rank W k := by
  have hp := p_mono h (k : ℤ)
  rw [p_eq_rank, p_eq_rank] at hp
  exact_mod_cast hp

theorem hseq_eq_hrank (A B : Fin r → ℕ) (k : ℕ) :
    hseq A B (k : ℤ) = (hrank A B k : ℤ) := by
  have hle : rank (fun i => min (A i) (B i)) k ≤ rank A k :=
    rank_mono (cap_le_left A B) k
  have hsub : rank (fun i => min (A i) (B i)) k ≤ rank A k + rank B k := by omega
  simp only [hseq, hrank_eq, Nat.cast_sub hsub, Nat.cast_add, p_eq_rank]
  rfl

/-- The strict unimodal-plateau conclusion for the actual natural-number rank function. -/
def RankPlateau {r : ℕ} (A B : Fin r → ℕ) : Prop :=
  ∃ m n : ℕ, m ≤ n ∧ n ≤ deg A ∧
    (∀ k, k < m → hrank A B k < hrank A B (k + 1)) ∧
    (∀ k, m ≤ k → k < n → hrank A B k = hrank A B (k + 1)) ∧
    (∀ k, n ≤ k → k < deg A → hrank A B (k + 1) < hrank A B k)

theorem exists_hrank_plateau {r : ℕ} {A B : Fin r → ℕ}
    (hAB : nint A = nint B) (hC : nint (cap A B) < nint A) : RankPlateau A B := by
  obtain ⟨m, n, hmn, hnE, hlower, hflat, hupper⟩ := exists_hseq_plateau hAB hC
  refine ⟨m, n, hmn, hnE, ?_, ?_, ?_⟩
  · intro k hk
    have h := hlower k hk
    rw [hseq_eq_hrank, hseq_eq_hrank] at h
    exact_mod_cast h
  · intro k hmk hkn
    have h := hflat k hmk hkn
    rw [hseq_eq_hrank, hseq_eq_hrank] at h
    exact_mod_cast h
  · intro k hnk hke
    have h := hupper k hnk hke
    rw [hseq_eq_hrank, hseq_eq_hrank] at h
    exact_mod_cast h

/-- Full positive R229 statement: a maximal plateau, strict increase before it, and strict
decrease after it for the actual rank numbers of two equal-degree boxes. -/
def RankUnimodal {r : ℕ} (A B : Fin r → ℕ) : Prop :=
  ∃ m n : ℕ, m ≤ n ∧ n ≤ deg A ∧
    (∀ k, k ≤ deg A → hrank A B k ≤ hrank A B m) ∧
    (∀ k, m ≤ k → k ≤ n → hrank A B k = hrank A B m) ∧
    (∀ k, k < m → hrank A B k < hrank A B (k + 1)) ∧
    (∀ k, m ≤ k → k < n → hrank A B k = hrank A B (k + 1)) ∧
    (∀ k, n ≤ k → k < deg A → hrank A B (k + 1) < hrank A B k)

theorem ranked_type_two_unimodal {r : ℕ} {A B : Fin r → ℕ}
    (hAB : nint A = nint B) (hC : nint (cap A B) < nint A) : RankUnimodal A B := by
  obtain ⟨m, n, hmn, hnE, hlower, hflat, hupper⟩ := exists_hseq_plateau hAB hC
  have hmax := max_plateau_of_strict_shape (f := fun k : ℕ => hseq A B (k : ℤ))
    hmn hnE hlower hflat hupper
  refine ⟨m, n, hmn, hnE, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hke
    have h := hmax.1 k hke
    rw [hseq_eq_hrank, hseq_eq_hrank] at h
    exact_mod_cast h
  · intro k hmk hkn
    have h := hmax.2 k hmk hkn
    rw [hseq_eq_hrank, hseq_eq_hrank] at h
    exact_mod_cast h
  · intro k hk
    have h := hlower k hk
    rw [hseq_eq_hrank, hseq_eq_hrank] at h
    exact_mod_cast h
  · intro k hmk hkn
    have h := hflat k hmk hkn
    rw [hseq_eq_hrank, hseq_eq_hrank] at h
    exact_mod_cast h
  · intro k hnk hke
    have h := hupper k hnk hke
    rw [hseq_eq_hrank, hseq_eq_hrank] at h
    exact_mod_cast h

#print axioms KiwiLean.R229.ranked_type_two_unimodal
#print axioms KiwiLean.R229.hseq_eq_hrank
#print axioms KiwiLean.R229.exists_hrank_plateau
#print axioms KiwiLean.R229.nonincreasing_tail_of_upper
#print axioms KiwiLean.R229.strict_tail_of_upper
#print axioms KiwiLean.R229.nonincreasing_tail_of_odd
#print axioms KiwiLean.R229.strict_tail_of_odd
#print axioms KiwiLean.R229.nonincreasing_tail_of_shared_head
#print axioms KiwiLean.R229.strict_tail_of_shared_head
#print axioms KiwiLean.R229.nonincreasing_tail_of_distinct
#print axioms KiwiLean.R229.strict_tail_of_distinct
#print axioms KiwiLean.R229.max_plateau_of_strict_shape
#print axioms KiwiLean.R229.tailLaws_hseq_of_no_gap
#print axioms KiwiLean.R229.exists_hseq_plateau_perm
#print axioms KiwiLean.R229.exists_hseq_plateau_shared_at
#print axioms KiwiLean.R229.exists_hseq_plateau
#print axioms KiwiLean.R229.hseq_perm
#print axioms KiwiLean.R229.maxCoord_perm

end KiwiLean.R229
