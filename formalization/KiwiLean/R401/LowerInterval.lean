module

public import KiwiLean.R401.ColexArtinianRealization

@[expose] public section

/-!
# Every intermediate lower Hilbert value occurs

Use the actual colex prefixes and their divisor shadows. Inserting a
monomial increases a given shadow exactly when its weight is at most that
degree. The drop therefore increases by at most one at each insertion.
-/

namespace KiwiLean.R401.LowerInterval

open Module MvPolynomial ColexShadow Monomial
open ApolarAlgebra TaggedApolarForm TaggedApolarRank TaggedTraceShape PencilNecessity

noncomputable section

def shadowSize (v D r M : ℕ) : ℕ :=
  (lowerShadowFinset r (initialPrefix v D M)).card

def drop (v d i j M : ℕ) : ℤ :=
  (M : ℤ) + (shadowSize v (d-i) i M : ℤ) -
    (shadowSize v (d-i) j M : ℤ) - (shadowSize v (d-i) (d-j) M : ℤ)

private theorem prefix_step {v D M : ℕ} (room : M < Fintype.card (Monomial v D)) :
    initialPrefix v D (M+1) =
      insert (enumeration v D ⟨M,room⟩) (initialPrefix v D M) := by
  classical
  have pos : position (enumeration v D ⟨M,room⟩) = M := by
    change ((enumeration v D).symm (enumeration v D ⟨M,room⟩)).val = M
    rw [OrderIso.symm_apply_apply]
  ext w
  rw [Finset.mem_insert, mem_initialPrefix, mem_initialPrefix]
  constructor
  · intro h
    by_cases small : position w < M
    · exact Or.inr small
    · left
      apply (enumeration v D).symm.injective
      apply Fin.ext
      change position w = position (enumeration v D ⟨M,room⟩)
      omega
  · rintro (eq | h)
    · rw [eq,pos]; omega
    · omega

private theorem shadowSize_eq_filter {v D r M : ℕ} (rD : r ≤ D) :
    shadowSize v D r M = ((initialPrefix v D M).filter (fun w => w.weight ≤ r)).card := by
  simpa only [shadowSize, Fintype.card_coe] using Fintype.card_congr
    (shadowEquivWeightSlice rD _ (initialPrefix_lower v D M))

theorem shadow_step {v D r M : ℕ} (rD : r ≤ D)
    (room : M < Fintype.card (Monomial v D)) :
    shadowSize v D r (M+1) = shadowSize v D r M +
       if (enumeration v D ⟨M,room⟩).weight ≤ r then 1 else 0 := by
  classical
  rw [shadowSize_eq_filter rD, shadowSize_eq_filter rD, prefix_step room, Finset.filter_insert]
  have noMem : enumeration v D ⟨M,room⟩ ∉ initialPrefix v D M := by
    rw [mem_initialPrefix]
    change ¬ ((enumeration v D).symm (enumeration v D ⟨M,room⟩)).val < M
    rw [OrderIso.symm_apply_apply]
    exact Nat.lt_irrefl M
  have noMemFilter : enumeration v D ⟨M,room⟩ ∉
      (initialPrefix v D M).filter (fun w => w.weight ≤ r) :=
    fun h => noMem (Finset.mem_filter.mp h).1
  split_ifs
  · rw [Finset.card_insert_of_notMem noMemFilter]
  · simp

theorem drop_step_le {v d i j M : ℕ} (ij : i ≤ j) (half : 2*j ≤ d)
    (room : M < Fintype.card (Monomial v (d-i))) :
    drop v d i j (M+1) ≤ drop v d i j M + 1 := by
  unfold drop
  rw [shadow_step (by omega : i ≤ d-i) room,
    shadow_step (by omega : j ≤ d-i) room,
    shadow_step (by omega : d-j ≤ d-i) room]
  by_cases a : (enumeration v (d-i) ⟨M,room⟩).weight ≤ i
  · have b : (enumeration v (d-i) ⟨M,room⟩).weight ≤ j := a.trans ij
    simp only [ite_eq_left a, ite_eq_left b]
    split_ifs <;> omega
  · simp only [ite_eq_right a, Nat.add_zero]
    split_ifs <;> omega

private theorem shadowSize_mono {v D r M N : ℕ} (rD : r ≤ D) (mn : M ≤ N) :
    shadowSize v D r M ≤ shadowSize v D r N := by
  rw [shadowSize_eq_filter rD, shadowSize_eq_filter rD]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨pre,weight⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨(mem_initialPrefix w).mpr
    (((mem_initialPrefix w).mp pre).trans_le mn),weight⟩

private theorem drop_zero (v d i j : ℕ) (ij : i ≤ j) (half : 2*j ≤ d) :
    drop v d i j 0 = 0 := by
  have empty : initialPrefix v (d-i) 0 = ∅ := by
    ext w
    simp only [mem_initialPrefix, Finset.notMem_empty, iff_false]
    omega
  unfold drop
  rw [shadowSize_eq_filter (by omega : i ≤ d-i),
    shadowSize_eq_filter (by omega : j ≤ d-i),
    shadowSize_eq_filter (by omega : d-j ≤ d-i), empty]
  simp

private theorem integer_walk_hits (u : ℕ → ℤ) (origin : u 0 = 0)
    (N : ℕ) (step : ∀ m < N, u (m+1) ≤ u m + 1)
    (z : ℤ) (nonnegative : 0 ≤ z) (le_end : z ≤ u N) :
    ∃ m ≤ N, u m = z := by
  induction N with
  | zero =>
    exact ⟨0, le_rfl, by omega⟩
  | succ N ih =>
    by_cases reached : z ≤ u N
    · obtain ⟨m,leM,eq⟩ := ih (fun m hm => step m (by omega)) reached
      exact ⟨m,by omega,eq⟩
    · have h := step N (Nat.lt_succ_self N)
      exact ⟨N+1,le_rfl,by omega⟩

theorem colex_prefix_realizes_intermediate {v d i j n N s : ℕ}
    (ij : i ≤ j) (half : 2*j ≤ d)
    (room : N ≤ Fintype.card (Monomial v (d-i)))
    (feasible : N + shadowSize v (d-i) i N ≤ n)
    (sn : s ≤ n) (covered : (n : ℤ) - s ≤ drop v d i j N) :
    ∃ M ≤ N, M + shadowSize v (d-i) i M ≤ n ∧
      shadowSize v (d-i) j M + shadowSize v (d-i) (d-j) M +
        (n-M-shadowSize v (d-i) i M) = s := by
  obtain ⟨M,mn,eq⟩ := integer_walk_hits (drop v d i j) (drop_zero v d i j ij half)
    N (fun m hm => drop_step_le ij half (hm.trans_le room)) ((n : ℤ)-s)
    (by omega) covered
  have shadowLe := shadowSize_mono (by omega : i ≤ d-i) mn (v:=v)
  have fits : M + shadowSize v (d-i) i M ≤ n := by omega
  refine ⟨M,mn,fits,?_⟩
  unfold drop at eq
  omega


/-- The gap-free lower part is realized by actual graded Artinian
algebras, not only by the numerical colex profile. -/
theorem realized_artinian_lower_interval {K : Type*} [Field K]
    {v d i j n N s : ℕ} (hi : 0 < i) (ij : i < j) (half : 2*j ≤ d) (positive : 0 < n)
    (good : ∀ k, 0 < k → k ≤ d → (k : K) ≠ 0)
    (room : N ≤ Fintype.card (Monomial v (d-i)))
    (feasible : N + shadowSize v (d-i) i N ≤ n)
    (sn : s ≤ n) (covered : (n : ℤ) - s ≤ drop v d i j N) :
    ∃ M ≤ N,
      let P := initialPrefix v (d-i) M
      let W := Fin (n-M-(lowerShadowFinset i P).card)
      let F : MvPolynomial (Vars (Fin (v+1)) P W) K := form d (paddedTerms P (i-1))
      let top := ordinaryTop d F
      IsArtinianRing (AlgebraOf top) ∧ Nonempty (GradedAlgebra (grade top)) ∧
        ∃ S : GradedSource K (AlgebraOf top) d,
          finrank K (S.piece i) = n ∧ finrank K (S.piece j) = s := by
  obtain ⟨M, mN, fits, exactValue⟩ :=
    colex_prefix_realizes_intermediate ij.le half room feasible sn covered
  refine ⟨M, mN, ?_⟩
  obtain ⟨artinian, grading, S, entry_i, entry_j⟩ :=
    ColexArtinianRealization.realized_colex_hilbert_pair (K:=K) v d i j n M
      hi ij half positive good (mN.trans room) fits
  exact ⟨artinian, grading, S, entry_i, entry_j.trans exactValue⟩

end

end KiwiLean.R401.LowerInterval
