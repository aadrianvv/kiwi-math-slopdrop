module
public import KiwiLean.P5a.Interpolate
public import KiwiLean.P5a.Occupation
public import KiwiLean.P5a.MovingVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Time pieces for moving targets

A block with integer left endpoint `a` has `q` subblocks of width `w`.
The first target determines consecutive time pieces by its first crossings
of their left edges. The last subblock includes the outer right endpoint.
No monotonicity of the second target is needed.
-/

@[expose] public section

namespace KiwiLean.P5a.MovingPieces

open Finset

noncomputable section

/-- Left edge of subblock `r`. The right edge of the parent is `edge a w q`. -/
def edge (a : ℤ) (w r : ℕ) : ℤ := a + (r : ℤ) * w

def lower (a : ℤ) (w r : ℕ) : ℤ := max a (edge a w r - w)

def upper (a : ℤ) (w q r : ℕ) : ℤ := min (edge a w q) (edge a w (r+1) + w)

/-- Include one neighboring subblock on each side when available. -/
def enlarged (a : ℤ) (w q r : ℕ) : Finset ℤ := Ico (lower a w r) (upper a w q r)

variable {a : ℤ} {w q r i j t : ℕ} {x y : ℕ → ℝ}

@[simp] theorem edge_zero (a : ℤ) (w : ℕ) : edge a w 0 = a := by simp [edge]

theorem edge_succ (a : ℤ) (w r : ℕ) : edge a w (r+1) = edge a w r + w := by
  unfold edge
  push_cast
  ring

theorem edge_mono (a : ℤ) (w : ℕ) : Monotone (edge a w) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h)
    (Int.natCast_nonneg _)) _

theorem enlarged_subset (a : ℤ) (w q r : ℕ) : enlarged a w q r ⊆ Ico a (edge a w q) := by
  intro z hz
  obtain ⟨hl, hu⟩ := mem_Ico.mp hz
  exact mem_Ico.mpr ⟨(le_max_left _ _).trans hl, hu.trans_le (min_le_left _ _)⟩

theorem enlarged_width (a : ℤ) (w : ℕ) (hr : r < q) :
    (w : ℤ) ≤ upper a w q r - lower a w r ∧ upper a w q r - lower a w r ≤ 3 * w := by
  have hl := edge_mono a w (Nat.zero_le r)
  have hu := edge_mono a w (show r+1 ≤ q from hr)
  rw [edge_zero] at hl
  rw [edge_succ] at hu
  rw [upper, lower, edge_succ]
  omega

theorem enlarged_card (a : ℤ) (w : ℕ) (hr : r < q) :
    w ≤ (enlarged a w q r).card ∧ (enlarged a w q r).card ≤ 3 * w := by
  have h := enlarged_width a w hr
  rw [enlarged, Int.card_Ico]
  omega

/-- The first crossing time of boundary `r`, with `j` as the sentinel.
The boundary `q` is never crossed, even when the target equals its value. -/
def cut (a : ℤ) (w q i j : ℕ) (x : ℕ → ℝ) (r : ℕ) : ℕ :=
  Nat.find (show ∃ t, j ≤ t ∨ (i ≤ t ∧ r < q ∧ (edge a w r : ℝ) ≤ x t) from ⟨j, .inl le_rfl⟩)

def piece (a : ℤ) (w q i j : ℕ) (x : ℕ → ℝ) (r : ℕ) : Finset ℕ :=
  Ico (cut a w q i j x r) (cut a w q i j x (r+1))

theorem cut_spec (a : ℤ) (w q i j : ℕ) (x : ℕ → ℝ) (r : ℕ) :
    let u := cut a w q i j x r
    j ≤ u ∨ (i ≤ u ∧ r < q ∧ (edge a w r : ℝ) ≤ x u) :=
  Nat.find_spec (show ∃ t, j ≤ t ∨ (i ≤ t ∧ r < q ∧ (edge a w r : ℝ) ≤ x t) from ⟨j, .inl le_rfl⟩)

theorem cut_mono (a : ℤ) (w q i j : ℕ) (x : ℕ → ℝ) : Monotone (cut a w q i j x) := by
  intro r s hrs
  unfold cut
  apply Nat.find_mono
  rintro t (h | ⟨hi, hs, hx⟩)
  · exact .inl h
  · exact .inr ⟨hi, hrs.trans_lt hs, (Int.cast_le.mpr (edge_mono a w hrs)).trans hx⟩

theorem cut_bounds (a : ℤ) (w q : ℕ) (hij : i ≤ j) (x : ℕ → ℝ) (r : ℕ) :
    i ≤ cut a w q i j x r ∧ cut a w q i j x r ≤ j := by
  unfold cut
  exact ⟨(cut_spec a w q i j x r).elim (fun h => hij.trans h) And.left, Nat.find_min' _ (.inl le_rfl)⟩

theorem cut_first (hij : i ≤ j) (hq : 0 < q)
    (hx : ∀ t ∈ Ico i j, (a : ℝ) ≤ x t) (w : ℕ) : cut a w q i j x 0 = i := by
  refine le_antisymm ?_ (cut_bounds _ _ _ hij _ _).1
  unfold cut
  apply Nat.find_min'
  rcases hij.eq_or_lt with he | he
  · exact .inl he.ge
  · exact .inr ⟨le_rfl, hq, by rw [edge_zero]; exact hx i (mem_Ico.mpr ⟨le_rfl, he⟩)⟩

theorem cut_last (a : ℤ) (w q : ℕ) (hij : i ≤ j) (x : ℕ → ℝ) : cut a w q i j x q = j := by
  refine le_antisymm (cut_bounds _ _ _ hij _ _).2 ?_
  unfold cut
  exact (cut_spec a w q i j x q).elim id (fun h => (lt_irrefl _ h.2.1).elim)

theorem cut_le_iff (hm : MonotoneOn x (Set.Ico i j)) (ht : t ∈ Ico i j) :
    cut a w q i j x r ≤ t ↔ r < q ∧ (edge a w r : ℝ) ≤ x t := by
  obtain ⟨hi, hj⟩ := mem_Ico.mp ht
  unfold cut
  constructor
  · intro h
    rcases Nat.find_spec (show ∃ u, j ≤ u ∨ (i ≤ u ∧ r < q ∧ (edge a w r : ℝ) ≤ x u)
      from ⟨j, .inl le_rfl⟩) with he | ⟨h₁, h₂, h₃⟩
    · exact (hj.not_ge (he.trans h)).elim
    · exact ⟨h₂, h₃.trans (hm ⟨h₁, h.trans_lt hj⟩ ⟨hi, hj⟩ h)⟩
  · exact fun h => Nat.find_min' _ (.inr ⟨hi, h⟩)

theorem piece_subset (a : ℤ) (w q : ℕ) (hij : i ≤ j) (x : ℕ → ℝ) (r : ℕ) :
    piece a w q i j x r ⊆ Ico i j := by
  intro t ht
  obtain ⟨hl, hu⟩ := mem_Ico.mp ht
  exact mem_Ico.mpr ⟨(cut_bounds _ _ _ hij _ _).1.trans hl, hu.trans_le (cut_bounds _ _ _ hij _ _).2⟩

/-- The pieces form a consecutive partition, allowing empty pieces when
the target jumps over a subblock. -/
theorem sum_pieces (hij : i ≤ j) (hq : 0 < q)
    (hx : ∀ t ∈ Ico i j, (a : ℝ) ≤ x t) (w : ℕ) (F : ℕ → ℝ) :
    ∑ r ∈ range q, ∑ t ∈ piece a w q i j x r, F t = ∑ t ∈ Ico i j, F t := by
  let c := cut a w q i j x
  have he (r : ℕ) : (∑ t ∈ piece a w q i j x r, F t) =
      (∑ t ∈ range (c (r+1)), F t) - (∑ t ∈ range (c r), F t) :=
    sum_Ico_eq_sub F (cut_mono _ _ _ _ _ _ (Nat.le_succ _))
  simp_rw [he]
  rw [sum_range_sub (fun r => ∑ t ∈ range (c r), F t), sum_Ico_eq_sub F hij]
  unfold c
  rw [cut_first hij hq hx, cut_last a w q hij]

/-- Exact characterization of a time piece, with the exception at the last
right endpoint explicit. -/
theorem mem_piece_iff (hij : i ≤ j) (hm : MonotoneOn x (Set.Ico i j)) (hr : r < q) :
    t ∈ piece a w q i j x r ↔ t ∈ Ico i j ∧ (edge a w r : ℝ) ≤ x t ∧
      (x t < (edge a w (r+1) : ℝ) ∨ r+1 = q) := by
  constructor
  · intro ht
    have h := piece_subset a w q hij x r ht
    obtain ⟨hl, hu⟩ := mem_Ico.mp ht
    refine ⟨h, ((cut_le_iff hm h).mp hl).2, or_iff_not_imp_right.mpr fun hne => ?_⟩
    exact lt_of_not_ge fun he => hu.not_ge ((cut_le_iff hm h).mpr ⟨by omega, he⟩)
  · rintro ⟨ht, hl, hu⟩
    refine mem_Ico.mpr ⟨(cut_le_iff hm ht).mpr ⟨hr, hl⟩, lt_of_not_ge fun he => ?_⟩
    obtain ⟨hr', hx⟩ := (cut_le_iff hm ht).mp he
    exact hu.elim (not_lt.mpr hx) hr'.ne

/-- If the separation is at most one subblock width, both targets lie in
the clipped enlargement attached to this piece. -/
theorem targets_in_enlarged (hij : i ≤ j) (hm : MonotoneOn x (Set.Ico i j))
    (hx : ∀ u ∈ Ico i j, x u ∈ Set.Icc (a : ℝ) (edge a w q))
    (hy : ∀ u ∈ Ico i j, y u ∈ Set.Icc (a : ℝ) (edge a w q))
    (hr : r < q) (ht : t ∈ piece a w q i j x r) (hd : |x t - y t| ≤ w) :
    x t ∈ Set.Icc (lower a w r : ℝ) (upper a w q r) ∧
    y t ∈ Set.Icc (lower a w r : ℝ) (upper a w q r) := by
  obtain ⟨ht', hl, hu⟩ := (mem_piece_iff hij hm hr).mp ht
  have hu' : x t ≤ (edge a w (r+1) : ℝ) := by
    rcases hu with hu | he
    · exact hu.le
    · rw [he]; exact (hx t ht').2
  simp only [lower, upper, Int.cast_max, Int.cast_min, Int.cast_sub, Int.cast_add,
    Int.cast_natCast, Set.mem_Icc, max_le_iff, le_min_iff]
  have hsep := abs_le.mp hd
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  exact ⟨⟨⟨(hx _ ht').1, by linarith⟩, (hx _ ht').2, by linarith⟩,
    ⟨(hy _ ht').1, by linarith⟩, (hy _ ht').2, by linarith⟩

/-- All integer clocks on a closed spatial interval are covered by the
trapezoidal clock on its half-open set of cells. -/
theorem clock_sum_le {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (S : ℝ) {l r : ℤ} (hlr : l < r) :
    (∑ k ∈ Icc l r, K (S - k)) ≤ 2 * ((Ico l r).card : ℝ) * blockClock K (Ico l r) S := by
  have hp : 0 < (Ico l r).card := card_pos.mpr ⟨l, mem_Ico.mpr ⟨le_rfl, hlr⟩⟩
  have hsub : Icc l r ⊆ Ico l r ∪ Ico (l+1) (r+1) := by
    intro k hk
    simp only [mem_union, mem_Ico]
    obtain ⟨_, _⟩ := mem_Icc.mp hk
    omega
  rw [blockClock_trapezoid, mul_assoc, mul_div_cancel₀ _ (by positivity :
    ((Ico l r).card : ℝ) ≠ 0), mul_div_cancel₀ _ (by norm_num)]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hK _)).trans ?_
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hK _)

/-- Enlargement costs a factor of at most three in width, and trapezoidal
averaging costs a further factor of two for endpoints. -/
theorem enlarged_clock_sum_le {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (S : ℝ) (a : ℤ)
    (hw : 0 < w) (hr : r < q) :
    (∑ k ∈ Icc (lower a w r) (upper a w q r), K (S - k)) ≤
      6 * w * blockClock K (enlarged a w q r) S := by
  have h := enlarged_width a w hr
  apply (clock_sum_le hK S (show lower a w r < upper a w q r by omega)).trans
  apply mul_le_mul_of_nonneg_right _ (blockClock_nonneg hK _ _)
  have hc : ((enlarged a w q r).card : ℝ) ≤ 3 * w := by exact_mod_cast (enlarged_card a w hr).2
  unfold enlarged at hc
  linarith

end
end KiwiLean.P5a.MovingPieces
