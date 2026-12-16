import KiwiLean.R412.InverseTable

/-!
# R412: the temporary table fits the nominal internal edges

Check the prolongation flags before the grid is drawn. If the
left side was prolonged it must be an artificial end. The same
holds at the right side for internal edges. On genuine pendant
edges use the long terminal allowance at the right side only.
No hypothesis about the positions after reconstruction is left.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {C : R.Catalogue} (A : C.Axes)
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ) {l : L} {x y : X}

namespace Panel

variable {c : B} (S : R.Panel c) (T : R.Trial) (H : R.LocalTests)

def leftFlag (f : S.F) := if S.S.reverse f then S.front f else S.back f
def rightFlag (f : S.F) := if S.S.reverse f then S.back f else S.front f

theorem extended_bounds (f : S.F) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ (S.tree T H).cost f) :
    let z := (S.oriented T H).toBase f t
    let m := R.amp*T.length (S.S.name f);
    -(if S.leftFlag f then T.extra (S.S.name f) else 0) ≤ z ∧
    z ≤ m + (if S.rightFlag f then T.extra (S.S.name f) else 0) := by
  let M := S.margins T H
  let m := R.amp*T.length (S.S.name f)
  change t ≤ M.left f + m + M.right f at hu
  change -(if S.leftFlag f then T.extra (S.S.name f) else 0) ≤ (if S.S.reverse f then (-1:ℝ) else 1) *
      (t - (M.left f + if S.S.reverse f then m else 0)) ∧
    (if S.S.reverse f then (-1:ℝ) else 1) * (t - (M.left f + if S.S.reverse f then m else 0))
      ≤ m + (if S.rightFlag f then T.extra (S.S.name f) else 0)
  cases hf : S.S.reverse f <;>
    simp only [leftFlag,rightFlag,hf,Bool.false_eq_true,ite_true,ite_false,M,margins] at hu ⊢ <;>
    constructor <;> linarith

end Panel

namespace Catalogue.Junctions

variable {N : C.Junctions} (U : R.Pins) (Q : ∀ e, N.Road e)

structure Stops (A : C.Axes) (Q : ∀ e, N.Road e) : Prop where
  left : ∀ c f, (C.panel c).leftFlag f = true →
    ∃ l, R.atlas.graph.src l = c ∧ R.plan.long l = (C.panel c).S.name f ∧ A.reverse l = true
  right : ∀ c f, (C.panel c).rightFlag f = true →
    (Q ((C.panel c).S.name f)).internal = true →
    ∃ l, R.atlas.graph.src l = c ∧ R.plan.long l = (C.panel c).S.name f ∧ A.reverse l = false

variable {A Q}
include U

theorem position_range (G : Stops A Q) (x : X) :
    0 ≤ D.pos x ∧ D.pos x ≤ T.longer ∧
      ((Q (C.edge (D.pick x))).internal = true → D.pos x ≤ R.amp*T.length (C.edge (D.pick x))) := by
  let c := (D.pick x).1
  let S := C.panel c
  let f := (D.pick x).2.val.1
  let e := C.edge (D.pick x)
  obtain ⟨hl,hr⟩ := S.extended_bounds T H f (D.nn x) (D.upper x)
  change -(if S.leftFlag f then T.extra e else 0) ≤ D.pos x at hl
  change D.pos x ≤ R.amp*T.length e + if S.rightFlag f then T.extra e else 0 at hr
  have hh (l : L) (hp : R.atlas.graph.src l = c) (he : R.plan.long l = e) :
      (if A.reverse l then R.amp*T.length e-D.pos x else D.pos x) < R.amp*T.length e := by
    have hu := A.no_extension D U (hp.trans (D.tag x).symm)
    have h₀ : D.display e x = D.pos x := D.display_self x
    rwa [Axes.facing,he,h₀] at hu
  refine ⟨?_,?_,?_⟩
  · by_cases hf : S.leftFlag f = true
    · obtain ⟨l,hp,he,hv⟩ := G.left c f hf
      have hu := hh l hp he
      rw [ite_eq_left hv] at hu
      linarith
    rwa [ite_eq_right hf,neg_zero] at hl
  · have hs : (if S.rightFlag f then T.extra e else 0) ≤ T.extra e := by
      split
      · exact le_rfl
      exact T.extra_nn H _
    unfold Trial.extra at hs
    unfold Trial.extra at hr
    linarith
  intro hi
  by_cases hf : S.rightFlag f = true
  · obtain ⟨l,hp,he,hv⟩ := G.right c f hf hi
    have hu := hh l hp he
    rw [hv,ite_eq_right Bool.false_ne_true] at hu
    exact hu.le
  rwa [ite_eq_right hf,add_zero] at hr

theorem table_range (G : Stops A Q) {e : E} (hx : (N.table D).onEdge e x) :
    0 ≤ (N.table D).pos e x ∧ (N.table D).pos e x ≤ T.longer ∧
      ((Q e).internal = true → (N.table D).pos e x ≤ R.amp*T.length e) := by
  by_cases hh : ∃ f, N.onPort f x
  · have hp : N.onPort e x := by
      change (if ∃ f, N.onPort f x then N.onPort e x else C.edge (D.pick x) = e) at hx
      rwa [ite_eq_left hh] at hx
    rw [(N.port D hp).2]
    have hu := mul_le_mul_of_nonneg_left (T.score_bounds H e x).2 (T.amp_pos W).le
    exact ⟨mul_nonneg (T.amp_pos W).le (T.score_bounds H e x).1,
      hu.trans (sub_nonneg.mp (T.extra_nn H e)),fun _ => hu⟩
  obtain rfl := (N.single D hh _).1.mp hx
  rw [(N.single D hh _).2]
  exact position_range D U G x

theorem road_fits (G : Stops A Q) (e : E) : (Q e).Fits D :=
  ⟨fun _ h => (table_range D U G h).1,fun hi _ h => (table_range D U G h).2.2 hi⟩

end Catalogue.Junctions
end KiwiLean.R412.Routing.Scheme
