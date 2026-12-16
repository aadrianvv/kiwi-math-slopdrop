import KiwiLean.R412.SidePaths

/-!
# R412 §§6–7: charges on an entire side of an edge

The leaf path extending a maximizing edge pays at most one noise
allowance for each edge in the star. The signs in all estimates refer
to travel away from the test endpoint, including on reversed paths.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V E J : Type*} (T : SplitTree V E)

def directed (z : E → ℝ) (x : V) (f : E) :=
  if T.side f x then T.cost f - z f else z f

def piece (z : E → ℝ) (x y : V) (f : E) :=
  if T.side f x = T.side f y then 0 else T.directed z x f

/-- All competing edge scores are at least -M, and one reaches P-M
unless P is zero. Empty sides are therefore included. -/
def carries (e : E) (b : Bool) (z : E → ℝ) (M P : ℝ) : Prop :=
  (∀ f, T.inSide e b f → -M ≤ T.directed z (T.endAt e b) f) ∧
  (P = 0 ∨ ∃ f, T.inSide e b f ∧ P-M ≤ T.directed z (T.endAt e b) f)

def suppressed (e : E) (b : Bool) (z : E → ℝ) : Prop :=
  ∀ f, T.inSide e b f → T.directed z (T.endAt e b) f = 0

variable [Fintype E] {leaf : J → V} {e : E} {b : Bool} {z : E → ℝ} {M P X k : ℝ}

theorem side_lower (hl : T.spans leaf) (hk : (Fintype.card E:ℝ) ≤ k) (hM : 0 ≤ M)
    (hc : T.carries e b z M P) (hX : T.sideMax leaf z e b (T.endAt e b) X) :
    P - k*M ≤ X := by
  let w (i : J) (f : E) := T.piece z (T.endAt e b) (leaf i) f + M
  have hw (i : J) (hi : T.side e (leaf i) = b) (f : E) : 0 ≤ w i f := by
    unfold w piece
    split
    · simpa using hM
    · next hn => linarith [hc.1 f (T.inSide_of_ne hi hn)]
  have he : ∃ i, T.side e (leaf i) = b ∧ P ≤ ∑ f, w i f := by
    rcases hc.2 with he|⟨f,hf,hp⟩
    · obtain ⟨i,hi⟩ := hl e b
      exact ⟨i,hi,he.trans_le (sum_nonneg fun f _ => hw i hi f)⟩
    obtain ⟨i,hi,hn⟩ := T.extend_to_leaf hl hf
    refine ⟨i,hi,le_trans ?_ (single_le_sum (f := w i) (fun g _ => hw i hi g) (mem_univ f))⟩
    unfold w piece
    rw [ite_eq_right hn]
    linarith
  obtain ⟨i,hi,hp⟩ := he
  unfold w at hp
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hp
  change P ≤ T.outward z (T.endAt e b) (leaf i) + (Fintype.card E:ℝ) * M at hp
  linarith [hX.2 i hi,mul_le_mul_of_nonneg_right hk hM]

theorem side_upper (hk : (Fintype.card E:ℝ) ≤ k) (hM : 0 ≤ M)
    (hc : ∀ f, T.inSide e b f → T.directed z (T.endAt e b) f ≤ M)
    (hX : T.sideMax leaf z e b (T.endAt e b) X) : X ≤ k*M := by
  obtain ⟨i,hi,hx⟩ := hX.1
  rw [← hx]
  calc
    _ ≤ ∑ _f : E, M := by
      refine sum_le_sum ?_
      intro f _
      split
      · exact hM
      · next hn => exact hc f (T.inSide_of_ne hi hn)
    _ ≤ k*M := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hk hM

theorem side_zero (hz : T.suppressed e b z)
    (hX : T.sideMax leaf z e b (T.endAt e b) X) : X = 0 := by
  obtain ⟨i,hi,hx⟩ := hX.1
  rw [← hx]
  refine sum_eq_zero ?_
  intro f _
  split
  · rfl
  · next hn => exact hz f (T.inSide_of_ne hi hn)

end KiwiLean.R412.SplitTree
