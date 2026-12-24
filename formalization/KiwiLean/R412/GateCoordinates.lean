import KiwiLean.R412.GeometricPadding
import KiwiLean.R412.ChannelMap

/-!
# R412: the gate in the coordinates of a finite star

The initial-star separator is a leaf edge. The outward score of
every edge measured from its gate is zero there. This is a purely
deterministic vertex test. Translate the compatible affine channels
to the near-side inequalities and a vacuous far-side restriction.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Perturbation.ChannelMap

variable {X G : Type*} {V F : Type} (P : ChannelMap G F) (T : SplitTree V F)
  (s : G → X → ℝ) (Y : G → Finset X) (A : ℝ)

structure AtGate (e : F) (u : X) : Prop where
  positive : 0 < T.cost e
  leaf : ∀ f, f ≠ e → T.inSide e false f
  vertex : ∀ f, T.directed ((P.reader s Y A).initial u) (T.u e) f = 0
  nonneg : ∀ x, 0 ≤ (P.reader s Y A).initial x e

variable {P T s Y A} {e f : F} {u : X} (H : P.AtGate T s Y A e u)

namespace AtGate

include H

theorem no_far (f : F) (h : T.inSide e true f) : False := by
  have hh := h.1
  by_cases he : f = e
  · rw [he,T.start] at hh
    contradiction
  rw [(H.leaf _ he).1] at hh
  contradiction

theorem rise (ha : 0 ≤ A) (f : F) (x : X) :
    |T.directed ((P.reader s Y A).initial x) (T.u e) f| =
      A*|s (P.name f) x - s (P.name f) u| := by
  have hu := H.vertex f
  rw [← P.jump s Y A ha,← sub_zero (T.directed _ _ _),← hu]
  unfold SplitTree.directed
  split
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
  · rfl

theorem value (ha : 0 ≤ A) (x : X) :
    T.directed ((P.reader s Y A).initial x) (T.u e) e =
      A*|s (P.name e) x - s (P.name e) u| := by
  rw [← H.rise ha,SplitTree.directed,T.start]
  exact (abs_of_nonneg (H.nonneg x)).symm

end AtGate
end KiwiLean.R412.Perturbation.ChannelMap
