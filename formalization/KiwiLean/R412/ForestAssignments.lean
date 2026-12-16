import KiwiLean.R412.ForestSeparation
import KiwiLean.R412.AssignmentBin

/-!
# R412: actual assignment tests of the finite trial

Specify an edge, a separated pair, a deterministic truncated-star
reader and a tag. Use all realizations of this assignment in the
given grid, and the half-open width-r bins of the corresponding
balancing coordinate. No separation test or padding witness is an
input of the resulting weighted tuple estimate.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Trial
open Adaptive Perturbation Tuples

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] {R : Scheme X J I B L E}
  [DecidableEq X] (T : R.Trial)

structure Assignment (n M : ℕ) where
  V : Type
  F : Type
  K : Type
  [edges : Fintype F]
  [leaves : Fintype K]
  Q : SplitTree V F
  P : ChannelMap E F
  c : B
  gates : T.Gates P Q c (amplification R.b n M)
  o : V
  leaf : K → V
  root : ∀ f, Q.side f o = false
  spans : Q.spans leaf
  g : F
  a : K
  b : K
  sep : Q.side g (leaf a) ≠ Q.side g (leaf b)

attribute [instance] Assignment.edges Assignment.leaves

namespace Assignment

variable {T} {m n M : ℕ} (A : T.Assignment n M) (W : Series T.D n M)
  (H : R.LocalTests) (U : R.Pins)

abbrev scores :=
  (W.array (T.reader A.P (amplification R.b n M))).scores (m := m)

def relation (r : ℝ) :=
  A.Q.sharing A.o A.leaf A.g A.a A.b (A.scores (m := m) W) {x | R.atlas.tag x = A.c} r

theorem clustered (r : ℝ) : Clustered (A.relation (m := m) W r) :=
  A.Q.clustered A.o A.leaf A.g A.a A.b (A.scores W) _ r

include H U

theorem certifies (hm : 0 < m) {r : ℝ} (hr : 1 ≤ r)
    (hd : ∀ x y, pdist T.D x y ≤ 2^n) :
    StarTest (pdist T.D) R.auxiliary ((M:ℝ)*separationFactor R.b R.T₀) r
      (A.relation (m := m) W r) := by
  let G := T.reader A.P (amplification R.b n M)
  have hc := separationFactor_one T.O.one (zero_le_one.trans H.T_large.1)
  refine (W.array G).local_test A.Q A.o A.leaf A.g A.a A.b {x | R.atlas.tag x = A.c}
    hm hc (W.covers G hc hr hd A.g) A.sep ?_ (SplitTree.slot r)
    (SplitTree.slot_width (zero_lt_one.trans_le hr)) _
    (A.Q.sharing_follows _ _ _ _ _ _ _ _ A.sep) ?_
  · intro x hx σ S hs y hy
    exact T.twelve H U W A.gates A.root A.spans hx hs hy
  intro σ x y h
  exact ⟨h.1.1,h.2.1.1⟩

end Assignment
end KiwiLean.R412.Routing.Scheme.Trial
