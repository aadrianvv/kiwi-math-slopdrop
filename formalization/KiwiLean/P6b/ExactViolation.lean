import Mathlib

/-! Exact two-chain violation ratios. The boundary rectangle is
oriented from the larger of the two smallest classes. -/
namespace KiwiLean.P6b.Exact
noncomputable section

def violation (s t d : ℕ) : ℝ :=
  ((s+d-1).choose (d-1):ℝ) / ((s+t).choose s:ℝ)

variable {s t S T d : ℕ}

theorem violation_succ (s t r : ℕ) :
    violation s t (r+1) = ((s+r).choose r:ℝ) / ((s+t).choose s:ℝ) := by
  simp only [violation,← Nat.add_assoc,Nat.add_sub_cancel]

theorem violation_pos (s t d : ℕ) : 0 < violation s t d := by
  unfold violation
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

private theorem strictly_more_choose {n m k : ℕ} (hk : 0 < k) (hn : k ≤ n) (h : n < m) :
    n.choose k < m.choose k := by
  apply lt_of_lt_of_le _ (Nat.choose_le_choose k (show n+1 ≤ m from h))
  rw [Nat.choose_succ_left n k hk]
  have := Nat.choose_pos (show k-1 ≤ n by omega)
  omega

theorem violation_left_step (s t d : ℕ) (hd : 1 ≤ d) :
    ((s+t+1:ℕ):ℝ)*violation (s+1) t d = ((s+d:ℕ):ℝ)*violation s t d := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [violation_succ,violation_succ,show s+1+r = s+r+1 by omega,
    show s+1+t = s+t+1 by omega,show s+r.succ = s+r+1 by omega,
    ← mul_div_assoc,← mul_div_assoc,div_eq_div_iff]
  · norm_cast
    have hh := Nat.choose_mul_succ_eq (s+r) r
    rw [show s+r+1-r = s+1 by omega] at hh
    calc
      _ = (s+r+1).choose r * ((s+t+1)*(s+t).choose s) := by ac_rfl
      _ = ((s+r+1).choose r * (s+1)) * (s+t+1).choose (s+1) := by
        rw [Nat.add_one_mul_choose_eq]; ac_rfl
      _ = _ := by rw [← hh]; ac_rfl
  · exact Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
  · exact Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))

theorem violation_left (hd : 1 ≤ d) (ht : d ≤ t) :
    StrictAnti (fun s ↦ violation s t d) := by
  refine strictAnti_nat_of_succ_lt (fun s ↦ ?_)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((s+t+1:ℕ):ℝ))
  rw [violation_left_step s t d hd]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) (violation_pos _ _ _)

theorem violation_right (hs : 1 ≤ s) (d : ℕ) :
    StrictAnti (fun t ↦ violation s t d) := by
  intro t T h
  unfold violation
  exact div_lt_div_of_pos_left (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_lt.mpr (strictly_more_choose hs (by omega) (by omega)))

theorem violation_orient (hd : 1 ≤ d) (ht : t ≤ s) :
    violation t s d ≤ violation s t d ∧
      (violation t s d = violation s t d ↔ d = 1 ∨ t = s) := by
  unfold violation
  rw [Nat.add_comm t s,← Nat.choose_symm_add (a := s) (b := t)]
  have hp : 0 < ((s+t).choose s:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.choose_le_choose _ (by omega))) hp.le,?_⟩
  constructor
  · intro he
    by_contra! h
    exact (div_lt_div_of_pos_right (Nat.cast_lt.mpr (strictly_more_choose
      (show 0 < d-1 by omega) (show d-1 ≤ t+d-1 by omega)
      (show t+d-1 < s+d-1 by omega))) hp).ne he
  · rintro (rfl|rfl) <;> simp

private theorem violation_rect (hd : 1 ≤ d) (ht : d ≤ t) (hs : t ≤ s)
    (hT : t ≤ T) (hS : s ≤ S) :
    violation S T d ≤ violation s t d ∧
      (violation S T d = violation s t d ↔ S = s ∧ T = t) := by
  have h₁ := violation_left hd (ht.trans hT)
  have h₂ := violation_right (hd.trans (ht.trans hs)) d
  refine ⟨(h₁.antitone hS).trans (h₂.antitone hT),?_⟩
  constructor
  · intro he
    have hh := le_antisymm (h₁.antitone hS) ((h₂.antitone hT).trans_eq he.symm)
    exact ⟨h₁.injective hh,h₂.injective (hh.symm.trans he)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem violation_optimal (hd : 1 ≤ d) (ht : d ≤ t) (hs : t ≤ s)
    (hT : t ≤ min S T) (hS : s ≤ max S T) :
    violation S T d ≤ violation s t d ∧
      (violation S T d = violation s t d ↔
        (S = s ∧ T = t) ∨ (d = 1 ∧ S = t ∧ T = s)) := by
  rcases le_total T S with h|h
  · rw [min_eq_right h] at hT
    rw [max_eq_left h] at hS
    obtain ⟨hle,he⟩ := violation_rect hd ht hs hT hS
    exact ⟨hle,he.trans (by omega)⟩
  · rw [min_eq_left h] at hT
    rw [max_eq_right h] at hS
    obtain ⟨hle,he⟩ := violation_rect hd ht hs hT hS
    obtain ⟨hle',he'⟩ := violation_orient hd h
    refine ⟨hle'.trans hle,?_⟩
    have hi : violation S T d = violation s t d ↔
        violation S T d = violation T S d ∧ violation T S d = violation s t d := by
      exact ⟨fun h₀ ↦ ⟨le_antisymm hle' (hle.trans_eq h₀.symm),
        le_antisymm hle (h₀.symm.trans_le hle')⟩,fun h₀ ↦ h₀.1.trans h₀.2⟩
    rw [hi,he,he']
    omega

#print axioms violation_left
#print axioms violation_right
#print axioms violation_optimal
end
end KiwiLean.P6b.Exact
