module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Straight-line planar drawings and a finite integer certificate criterion. -/

@[expose] public section
namespace KiwiLean.Wave45_5

/-- A straight-line drawing uses distinct vertex locations, has no vertex on
another edge, and permits intersections of different edges only at common endpoints. -/
structure StraightLineDrawing {V : Type*} (G : SimpleGraph V) where
  point : V → ℝ × ℝ
  injective : Function.Injective point
  vertex_on_edge : ∀ a b, G.Adj a b → ∀ c,
    point c ∈ segment ℝ (point a) (point b) → c = a ∨ c = b
  edge_intersection : ∀ a b c d, G.Adj a b → G.Adj c d → s(a,b) ≠ s(c,d) →
    ∀ z, z ∈ segment ℝ (point a) (point b) → z ∈ segment ℝ (point c) (point d) →
      ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ z = point v

def HasStraightLineDrawing {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (StraightLineDrawing G)

/-- The oriented determinant of three points, evaluated on the integer
coordinates of the witness certificate. -/
def turn {R : Type*} [Ring R] (a b c : R × R) : R :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

private theorem turn_affine (a b c d : ℝ × ℝ) {x y : ℝ} (h : x+y = 1) :
    turn a b (x • c + y • d) = x*turn a b c + y*turn a b d := by
  change turn a b (x*c.1+y*d.1,x*c.2+y*d.2) = _
  rw [show x = 1-y by linarith only [h]]
  simp only [turn]
  ring

private theorem turn_left (a b : ℝ × ℝ) : turn a b a = 0 := by
  simp [turn]

private theorem turn_right (a b : ℝ × ℝ) : turn a b b = 0 := by
  unfold turn
  ring

private theorem turn_of_mem_segment {a b z : ℝ × ℝ} (hz : z ∈ segment ℝ a b) :
    turn a b z = 0 := by
  obtain ⟨x,y,_,_,hxy,rfl⟩ := hz
  rw [turn_affine a b a b hxy, turn_left, turn_right, mul_zero, mul_zero, add_zero]

private theorem turn_ne_zero_of_same_side {a b c d z : ℝ × ℝ}
    (hside : 0 < turn a b c * turn a b d) (hz : z ∈ segment ℝ c d) :
    turn a b z ≠ 0 := by
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := hz
  rw [turn_affine a b c d hxy]
  have hxy' : 0 < x ∨ 0 < y := by
    by_contra! hh
    linarith only [hxy,hh.1,hh.2]
  rcases mul_pos_iff.mp hside with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · rcases hxy' with h | h
    · exact (add_pos_of_pos_of_nonneg (mul_pos h hc) (mul_nonneg hy hd.le)).ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg hx hc.le) (mul_pos h hd)).ne'
  · rcases hxy' with h | h
    · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hc)
        (mul_nonpos_of_nonneg_of_nonpos hy hd.le)).ne
    · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hx hc.le)
        (mul_neg_of_pos_of_neg h hd)).ne

private theorem eq_shared_endpoint {a b c z : ℝ × ℝ} (h : turn a b c ≠ 0)
    (hz : z ∈ segment ℝ a b) (hw : z ∈ segment ℝ a c) : z = a := by
  have hzero := turn_of_mem_segment hz
  obtain ⟨x,y,_,_,hxy,rfl⟩ := hw
  rw [turn_affine a b a c hxy, turn_left, mul_zero, zero_add] at hzero
  have hy : y = 0 := (mul_eq_zero.mp hzero).resolve_right h
  have hx : x = 1 := by linarith only [hxy,hy]
  simp [hx,hy]

private def realPoint (p : ℤ × ℤ) : ℝ × ℝ := ((p.1:ℝ),(p.2:ℝ))

private theorem turn_cast (a b c : ℤ × ℤ) :
    turn (realPoint a) (realPoint b) (realPoint c) = ((turn a b c : ℤ) : ℝ) := by
  simp only [turn, realPoint, Int.cast_sub, Int.cast_mul]

/-- Distinct integer points in general position give a straight-line drawing
when every pair of vertex-disjoint edges passes the signed determinant test. -/
theorem hasStraightLineDrawing_of_integer {V : Type*} (G : SimpleGraph V)
    (p : V → ℤ × ℤ) (hinj : Function.Injective p)
    (hgen : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → turn (p a) (p b) (p c) ≠ 0)
    (hsep : ∀ a b c d, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      0 < turn (p a) (p b) (p c) * turn (p a) (p b) (p d) ∨
      0 < turn (p c) (p d) (p a) * turn (p c) (p d) (p b)) :
    HasStraightLineDrawing G := by
  classical
  let P : V → ℝ × ℝ := fun a => realPoint (p a)
  have hgen' (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      turn (P a) (P b) (P c) ≠ 0 := by
    rw [show turn (P a) (P b) (P c) = ((turn (p a) (p b) (p c) : ℤ) : ℝ)
      from turn_cast _ _ _]
    exact_mod_cast hgen a b c hab hac hbc
  refine ⟨⟨P, ?_, ?_, ?_⟩⟩
  · intro a b h
    apply hinj
    apply Prod.ext
    · have h' := congrArg Prod.fst h
      change ((p a).1:ℝ) = (p b).1 at h'
      exact_mod_cast h'
    · have h' := congrArg Prod.snd h
      change ((p a).2:ℝ) = (p b).2 at h'
      exact_mod_cast h'
  · intro a b hab c hc
    by_contra! h
    exact hgen' a b c hab.ne h.1.symm h.2.symm (turn_of_mem_segment hc)
  · intro a b c d hab hcd hne z hz hw
    by_cases hac : a = c
    · subst c
      have hbd : b ≠ d := fun h => hne (h ▸ rfl)
      exact ⟨a,Or.inl rfl,Or.inl rfl,
        eq_shared_endpoint (hgen' a b d hab.ne hcd.ne hbd) hz hw⟩
    by_cases had : a = d
    · subst d
      have hbc : b ≠ c := fun h => hne (h ▸ Sym2.eq_swap)
      rw [segment_symm] at hw
      exact ⟨a,Or.inl rfl,Or.inr rfl,
        eq_shared_endpoint (hgen' a b c hab.ne hcd.ne.symm hbc) hz hw⟩
    by_cases hbc : b = c
    · subst c
      rw [segment_symm] at hz
      exact ⟨b,Or.inr rfl,Or.inl rfl,
        eq_shared_endpoint (hgen' b a d hab.ne.symm hcd.ne had) hz hw⟩
    by_cases hbd : b = d
    · subst d
      rw [segment_symm] at hz hw
      exact ⟨b,Or.inr rfl,Or.inr rfl,
        eq_shared_endpoint (hgen' b a c hab.ne.symm hcd.ne.symm hac) hz hw⟩
    rcases hsep a b c d hab hcd hac had hbc hbd with h | h
    · have hr : 0 < turn (P a) (P b) (P c) * turn (P a) (P b) (P d) := by
        dsimp only [P]
        rw [turn_cast, turn_cast]
        exact_mod_cast h
      exact False.elim (turn_ne_zero_of_same_side hr hw (turn_of_mem_segment hz))
    · have hr : 0 < turn (P c) (P d) (P a) * turn (P c) (P d) (P b) := by
        dsimp only [P]
        rw [turn_cast, turn_cast]
        exact_mod_cast h
      exact False.elim (turn_ne_zero_of_same_side hr hz (turn_of_mem_segment hw))

end KiwiLean.Wave45_5

#print axioms KiwiLean.Wave45_5.hasStraightLineDrawing_of_integer
