import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A polygon traversed at equal time per edge, without invoking an
unordered nearest-point correspondence. Consecutive subintervals share
exactly their endpoint. The original and reference polygons may use
the same increasing clock even if their metric edge lengths differ. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryPolygon
open unitInterval
open scoped unitInterval

def draw (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0,_ => a 0
  | n+1,u => draw a n u + max 0 (min 1 (u-n)) * (a (n+1)-a n)

theorem draw_continuous (a : ℕ → ℝ) (n : ℕ) : Continuous (draw a n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun u : ℝ => draw a n u + max 0 (min 1 (u-n)) * (a (n+1)-a n))
    exact ih.add (((continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))).mul continuous_const))

theorem draw_after (a : ℕ → ℝ) (n : ℕ) (u : ℝ) (hn : (n:ℝ) ≤ u) : draw a n u = a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (n:ℝ)+1 ≤ u := by exact_mod_cast hn
    rw [draw,ih (by linarith),min_eq_left (show 1 ≤ u-n by linarith),
      max_eq_right (show (0:ℝ) ≤ 1 by norm_num)]
    ring

theorem draw_cell (a : ℕ → ℝ) (m k : ℕ) (km : k < m) (u : ℝ)
    (lo : (k:ℝ) ≤ u) (hi : u ≤ (k:ℝ)+1) :
    draw a m u = (1-(u-k))*a k + (u-k)*a (k+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp km with lt | rfl
    · have h : ((k+1:ℕ):ℝ) ≤ m := by exact_mod_cast lt
      push_cast at h
      rw [draw,max_eq_left (show min 1 (u-m) ≤ 0 from (min_le_right _ _).trans (by linarith)),
        zero_mul,add_zero,ih lt]
    · rw [draw,draw_after a k u lo,min_eq_right (show u-k ≤ 1 by linarith),
        max_eq_right (sub_nonneg.mpr lo)]
      ring

theorem cell_exists (n : ℕ) (hn : 0 < n) (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ n) :
    ∃ k : ℕ, k < n ∧ (k:ℝ) ≤ u ∧ u ≤ (k:ℝ)+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 0 < n ∧ u ≤ n
    · obtain ⟨k,km,l,r⟩ := ih h.1 h.2
      exact ⟨k,by omega,l,r⟩
    · refine ⟨n,Nat.lt_succ_self _,?_,?_⟩
      · by_cases nz : n=0
        · simpa only [nz,Nat.cast_zero] using lo
        · exact le_of_not_ge (fun bad => h ⟨Nat.pos_of_ne_zero nz,bad⟩)
      · exact_mod_cast hi

abbrev XY := ℝ×ℝ

def polygon (a : ℕ → XY) (m : ℕ) (t : I) : XY :=
  (draw (fun i => (a i).1) m ((m:ℝ)*t), draw (fun i => (a i).2) m ((m:ℝ)*t))

theorem polygon_continuous (a : ℕ → XY) (m : ℕ) : Continuous (polygon a m) :=
  ((draw_continuous _ _).comp (continuous_const.mul continuous_subtype_val)).prodMk
    ((draw_continuous _ _).comp (continuous_const.mul continuous_subtype_val))

theorem polygon_at (a : ℕ → XY) (m k : ℕ) (km : k<m) (t : I)
    (lo : (k:ℝ) ≤ (m:ℝ)*t) (hi : (m:ℝ)*t ≤ (k:ℝ)+1) :
    let r := (m:ℝ)*t-k
    polygon a m t = ((1-r)*(a k).1+r*(a (k+1)).1,(1-r)*(a k).2+r*(a (k+1)).2) := by
  exact Prod.ext (draw_cell _ m k km _ lo hi) (draw_cell _ m k km _ lo hi)

#print axioms polygon_at
#print axioms polygon_continuous
end KiwiLean.R404.OrdinaryPolygon
end
