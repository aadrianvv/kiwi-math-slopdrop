import KiwiLean.P6b.ExactArithmetic

/-! The exact rounded comparison constraint for the two polar graphs.
All finite arithmetic uses unordered comparable pairs. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Extremes Finset
open scoped Classical
noncomputable section

def targetEdges (p : ℝ) (n : ℕ) := ⌈(1-p)*(n.choose 2:ℝ)⌉₊

variable {p : ℝ} {n : ℕ}

theorem targetEdges_le (hp : 0 ≤ p) (n : ℕ) : targetEdges p n ≤ n.choose 2 :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ hp))

theorem targetEdges_lower (p : ℝ) (n : ℕ) :
    (1-p)*(n.choose 2:ℝ) ≤ targetEdges p n := Nat.le_ceil _

theorem targetEdges_upper (hp : p ≤ 1) (n : ℕ) :
    (targetEdges p n:ℝ) < (1-p)*(n.choose 2:ℝ)+1 :=
  Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg _))

theorem complementary_le (hp : 0 ≤ p) (n : ℕ) :
    ((n.choose 2 - targetEdges p n:ℕ):ℝ) ≤ p*(n.choose 2:ℝ) := by
  rw [Nat.cast_sub (targetEdges_le hp n)]
  linarith only [targetEdges_lower p n]

theorem target_cap {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hp : p ≤ 1) (he : G.edgeFinset.card = targetEdges p (Fintype.card V)) :
    density G ≤ cap p (Fintype.card V) ∧
    cap p (Fintype.card V)*(Fintype.card V:ℝ)^2 ≤ density G*(Fintype.card V:ℝ)^2+2 := by
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h₁ := targetEdges_lower p (Fintype.card V)
  have h₂ := targetEdges_upper hp (Fintype.card V)
  have h₃ := density_edges G
  rw [he] at h₃
  rw [Nat.cast_choose_two] at h₁ h₂
  have hc : cap p (Fintype.card V)*(Fintype.card V:ℝ)^2 =
      p*(Fintype.card V:ℝ)^2 + (1-p)*(Fintype.card V:ℝ) := by
    unfold cap
    field_simp
  constructor
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn)
    linarith only [h₁,h₃,hc]
  · linarith only [h₂,h₃,hc]

variable (V : Type) [Fintype V] [PartialOrder V] [Nonempty V]

theorem compare_edges : (compGraph V).edgeFinset.card = comparisons V := by
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh := density_edges (compGraph V)
  rw [comp_density,mul_sub,mul_one,
    mul_div_cancel₀ _ (by positivity : (Fintype.card V:ℝ)^2 ≠ 0)] at hh
  exact_mod_cast (show ((compGraph V).edgeFinset.card:ℝ) = comparisons V by linarith only [hh])

theorem incomparability_edges :
    ((compGraph V)ᶜ).edgeFinset.card + comparisons V = (Fintype.card V).choose 2 := by
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh := density_edges (compGraph V)ᶜ
  have h₁ : (Fintype.card V:ℝ)^2 * (1/(Fintype.card V:ℝ)) = Fintype.card V := by
    field_simp
  rw [compl_density,mul_add,h₁,
    mul_div_cancel₀ _ (by positivity : (Fintype.card V:ℝ)^2 ≠ 0)] at hh
  have he : (((compGraph V)ᶜ).edgeFinset.card:ℝ) + comparisons V =
      ((Fintype.card V).choose 2:ℝ) := by
    rw [Nat.cast_choose_two]
    linarith only [hh]
  exact_mod_cast he

theorem complement_target (hp : 0 ≤ p)
    (hc : comparisons V = (Fintype.card V).choose 2 - targetEdges p (Fintype.card V)) :
    ((compGraph V)ᶜ).edgeFinset.card = targetEdges p (Fintype.card V) := by
  have hh := incomparability_edges V
  have he := targetEdges_le hp (Fintype.card V)
  omega

#print axioms target_cap
#print axioms compare_edges
#print axioms complement_target
end
end KiwiLean.P6b.Exact
