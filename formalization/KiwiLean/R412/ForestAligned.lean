import KiwiLean.R412.ForestSearch
import KiwiLean.R412.AlignedRadial

/-!
# R412: the accepted point, aligned clock and coherent minimizer

Use the quantifier over implementing schedules in the forest
search. The exact decoded ruler data are therefore retained by
an actual passing run with the stated bit bound. The coherent
minimum is formed after the search has returned this point.
The downstream invariant retains feasibility and precision;
provenance under a fixed schedule is kept in the traced theorem,
so a passing random tape can use the same geometric argument.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump

variable {X J I B L E : Type*} [Fintype X] [DecidableEq X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] (R : Scheme X J I B L E)

def Reached (y : Point R.sheet.size) (W : History X R.M) : Prop :=
  let S := R.sheet
  let P := S.matrix S.indices
  let a := cutBound R.N (Fintype.card X)
  ∃ (lp : Point S.size → Point S.size) (p : Point S.size → History X R.M),
    LinearOracle P.feasible lp ∧ (∀ c, P.basic (lp c)) ∧ S.Implements S.indices R.aux R.b p ∧
    Adaptive.search lp (Clock.attempt R.N (S.coor S.indices) univ.toList
      (fun _ : Unit => p) (fun _ _ _ => ())) a (outer S.size a) () (lp (fun _ => 0))
        = some ((),y) ∧ W = p y ∧
    P.feasible y ∧ Precision y (solutionBits S.size (S.height S.size) (Tests.blockBits R.enc) a)

structure Trial where
  y : Point R.sheet.size
  W : History X R.M
  feasible : (R.sheet.matrix R.sheet.indices).feasible y
  precision : Precision y (solutionBits R.sheet.size (R.sheet.height R.sheet.size)
    (Tests.blockBits R.enc) (cutBound R.N (Fintype.card X)))
  C : Clock X (J×I×X) R.M R.N R.sheet.size
  O : R.sheet.Aligned R.sheet.indices R.aux R.b y C
  complete : C.Complete W
  start : ∀ u v, pdist (W.previous 0) u v = 0
  passing : C.Passing W
  D : PseudoMetricSpace X
  joint : R.plan.Joint O.vector R.b (C.delta W R.N) D

variable {R}

theorem Solved.traced_trial (U : R.Solved) (H : R.Checks) (x : X) :
    ∃ T : R.Trial, R.Reached T.y T.W := by
  obtain ⟨⟨q,hq⟩,lp,ho,hb,hr⟩ := U
  have hn := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
  obtain ⟨p,hp,h⟩ := hq.align (H.schedule x) x (ScaleTable.depth_pos R.b hn)
    (ScaleTable.cardinal R.b)
  obtain ⟨y,C₀,he,hy,hprec,O₀,_,_,hp₀,_⟩ := hr p hp
  obtain ⟨C,O,hw,h0⟩ := h y hy
  have ht : C.Passing (p y) := by
    intro q hq
    have hu := hp₀ q hq
    rw [O₀.coor,O₀.values] at hu
    rw [O.coor,O.values]
    exact hu
  obtain ⟨D,hj⟩ := O.final_choice R.plan H.paths (p y)
  exact ⟨⟨y,p y,hy,hprec,C,O,hw,h0,ht,D,hj⟩,lp,p,ho,hb,hp,he,rfl,hy,hprec⟩

theorem Solved.trial (U : R.Solved) (H : R.Checks) (x : X) : Nonempty R.Trial := by
  obtain ⟨T,_⟩ := U.traced_trial H x
  exact ⟨T⟩

theorem Trial.small_ball (T : R.Trial) {j : ℕ} {u v : X} (hj : j ≤ R.N)
    (hu : pdist (T.C.delta T.W j) u v < T.C.u j) : T.C.base j u v < 1/4 :=
  Clock.global_small_ball T.O.input T.complete T.passing hj hu

end KiwiLean.R412.Routing.Scheme
