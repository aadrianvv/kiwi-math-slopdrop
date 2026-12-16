import KiwiLean.R412.RationalJoint
import KiwiLean.R412.RationalRadius
import KiwiLean.R412.ClockRunFull

/-!
# R412: the observable final metric

The passing state now suffices to compute the quotient: no real
minimum, route selector, history or old pseudometric is supplied.
The output table is materialized by vertex before drawing partitions.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Bump.Exact.Tables
open Adaptive Shifts.Exact RandomClock

variable {X I B L E : Type*} [DecidableEq X] {m M N : ℕ} {n : E → ℕ}
    (T : Tables X I L E N m n)

def terminal (D : ℚ) (raw : E → X → ℚ) (y : Point m) (s : Stage X M) :=
  square T.vertices (T.board.joint (T.vector M D raw y) T.b s.previous)

namespace Matches

variable [Fintype L] [DecidableEq L] [Fintype X] {aux : X → Prop} {b : ℝ}
    {S : Sheet X I B L E N} {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
    {T : Tables X I L E N m S.steps} (H : T.Matches J aux b) {V : StarPlan S.atlas E}
    (hp : S.parts = V.parts) {D : ℚ} {raw : E → X → ℚ} (hD : (D:ℝ) = S.D)
    (ht : ∀ e x, (raw e x:ℝ) = (S.ruler e).ρ x)
    {s : Stage X M} {W : History X M}

include H hp hD ht

theorem terminal_eq (O : S.Aligned J aux b y C) {d : PseudoMetricSpace X}
    (hj : V.Joint O.vector b (C.delta W N) d) (hs : Scores s.previous (C.delta W N)) :
    Scores (T.terminal D raw y s) d := by
  have hc : ∀ x, x ∈ T.vertices := by
    intro x
    rw [H.vertices]
    exact Finset.mem_toList.mpr (Finset.mem_univ _)
  rw [terminal,square_eq hc]
  apply Board.joint_eq H.routes (H.parts.trans hp) (H.vector_eq hD ht O) hs T.b
  rw [H.b_eq]
  exact hj

theorem terminal_passed
    (ha : ∀ x z, ∃ p, S.atlas.path x z p)
    (hh : PassedFull (T.kit M) (S.Aligned J aux b) y s) :
    ∃ (C : Clock X I M N m) (W : History X M) (O : S.Aligned J aux b y C)
      (d : PseudoMetricSpace X),
      C.Complete W ∧ W.previous 0 = Clock.initial X ∧ W.tower = s.tower ∧
      s.tower.SelfNamed ∧ C.Passing W ∧ V.Joint O.vector b (C.delta W N) d ∧
      Scores (T.terminal D raw y s) d := by
  obtain ⟨C,W,_,O,_,_,hw,h0,he,hn,hh,hs⟩ := hh
  obtain ⟨d,hj⟩ := O.final_choice V ha W
  exact ⟨C,W,O,d,hw,h0,he,hn,hh,hj,H.terminal_eq hp hD ht O hj hs⟩

#print axioms terminal_eq
#print axioms terminal_passed
end Matches
end KiwiLean.R412.Bump.Exact.Tables
