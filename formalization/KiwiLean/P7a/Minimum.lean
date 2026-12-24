import KiwiLean.P7a.Lower

/-! Existence of a graph attaining the minimum booksize. -/
namespace KiwiLean.P7a

/-- Rounding a feasible bound down preserves feasibility since codegrees are integers. -/
private lemma attains_floor {n : ℕ} {m b : ℝ} (h : Attains n m b) :
    Attains n m ⌊b⌋₊ := by
  obtain ⟨V, F, D, G, E, hcard, cov, hm, book⟩ := h
  refine ⟨V, F, D, G, E, hcard, cov, hm, fun v w hvw => ?_⟩
  exact Nat.cast_le.mpr (Nat.le_floor (book v w hvw))

/-- For any edge threshold the least feasible bound is attained, provided the
feasible set is nonempty and bounded below. The latter excludes edgeless graphs,
for which the book bound would be vacuous. -/
theorem attains_min {n : ℕ} {m x y : ℝ}
    (low : ∀ b : ℝ, Attains n m b → x ≤ b) (hi : Attains n m y) :
    IsLeast {b : ℝ | Attains n m b} (sInf {b : ℝ | Attains n m b}) := by
  classical
  have hex : ∃ k : ℕ, Attains n m k := ⟨⌊y⌋₊, attains_floor hi⟩
  have least : IsLeast {b : ℝ | Attains n m b} (Nat.find hex : ℝ) := by
    refine ⟨Nat.find_spec hex, ?_⟩
    intro b hb
    have hn : 0 ≤ b := by
      by_contra! h
      obtain ⟨V, F, D, G, E, hcard, cov, hm, book⟩ := hb
      apply (sub_lt_self x zero_lt_one).not_ge
      refine low (x - 1) ⟨V, F, D, G, E, hcard, cov, hm, fun v w hvw => ?_⟩
      exact (h.not_ge ((Nat.cast_nonneg _).trans (book v w hvw))).elim
    exact (Nat.le_floor_iff hn).mp (Nat.find_min' hex (attains_floor hb))
  rw [least.csInf_eq]
  exact least

/-- Minimum booksize at the strict linear edge deficit, whenever the feasible
set is nonempty and bounded below. -/
noncomputable def gamma (n : ℕ) (c : ℝ) : ℝ :=
  sInf {b : ℝ | Attains n ((n : ℝ) ^ 2 / 4 - c * n) b}

theorem gamma_min {n : ℕ} {c x y : ℝ}
    (low : ∀ b : ℝ, Attains n ((n : ℝ) ^ 2 / 4 - c * n) b → x ≤ b)
    (hi : Attains n ((n : ℝ) ^ 2 / 4 - c * n) y) :
    IsLeast {b : ℝ | Attains n ((n : ℝ) ^ 2 / 4 - c * n) b} (gamma n c) :=
  attains_min low hi

end KiwiLean.P7a
