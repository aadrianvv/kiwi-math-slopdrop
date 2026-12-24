import KiwiLean.P5e.TileBranches
import KiwiLean.P5e.TileShift

/-! A pair of wide overlapping roots absorbs the full range of the
path. Their additive depth offset does not affect the dimension bound. -/
namespace KiwiLean.P5e.Spatial.Tile
noncomputable section

variable {I J : Tile} {x L : ℝ} {m d : ℕ}

theorem roots (W : ℝ) (hL : 0 < L) :
    ∃ (m : ℕ) (I J : Tile), I.offset J ∧ I.len = 2^m*L ∧
      ∀ x : ℝ, |x| ≤ W → I.covers x ∧ J.covers x := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (3*W/L) (by norm_num : (1:ℝ) < 2)
  let B := (2:ℝ)^m*L
  have hp : 0 < B := by unfold B; positivity
  have hw : 3*W < B := (div_lt_iff₀ hL).mp hm
  refine ⟨m,⟨-B/3,B,hp⟩,⟨-2*B/3,B,hp⟩,⟨rfl,0,?_⟩,rfl,?_⟩
  · simp only [Int.cast_zero]
    ring
  intro x hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  simp only [covers,hi]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem offset.branches (h : I.offset J) (x : ℝ) (n : ℕ) :
    (I.branch x n).offset (J.branch x n) ∨ (J.branch x n).offset (I.branch x n) := by
  induction n with
  | zero => exact .inl h
  | succ n ih =>
    rw [branch,branch]
    rcases ih with g | g
    · exact .inr (g.children _ _)
    · exact .inl (g.children _ _)

theorem offset.margin_at (h : I.offset J) (hi : I.covers x) (hj : J.covers x) (n : ℕ) :
    (I.branch x n).margin x ∨ (J.branch x n).margin x := by
  rcases h.branches x n with g | g
  · exact g.one_margin (branch_covers hi n) (branch_covers hj n)
  · exact (g.one_margin (branch_covers hj n) (branch_covers hi n)).symm

theorem branch_scale (hl : I.len = 2^m*L) (x : ℝ) (d j : ℕ) :
    ((2:ℝ)^d)^j * (I.branch x (m + d*j)).len = L := by
  rw [branch_len,hl,pow_add,pow_mul]
  field_simp

theorem leaf_scale {k : ℕ} (hl : I.len = 2^m * (2:ℝ)^k) (d n : ℕ)
    (u : Fin (m+k+d*n) → Bool) :
    (desc (m+k+d*n) u I).len = 1 / ((2:ℝ)^d)^n := by
  rw [desc_len,hl,pow_add,pow_add,pow_mul]
  field_simp

theorem margin.interior {a b ρ : ℝ} {T : Tile} (h : T.margin x) (hp : 0 < ρ)
    (ha : 6*ρ*(x-a) ≤ ρ*T.len) (hb : 6*ρ*(b-x) ≤ ρ*T.len) :
    T.lo ≤ a ∧ b ≤ T.hi := by
  have h₁ : 6*(x-a) ≤ T.len := le_of_mul_le_mul_left (by linarith only [ha]) hp
  have h₂ : 6*(b-x) ≤ T.len := le_of_mul_le_mul_left (by linarith only [hb]) hp
  exact ⟨h.1.trans (by linarith),le_trans (by linarith) h.2⟩

#print axioms offset.margin_at
#print axioms roots
end
end KiwiLean.P5e.Spatial.Tile