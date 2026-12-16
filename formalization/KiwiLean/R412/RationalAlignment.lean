import KiwiLean.R412.RationalTables

/-!
# R412: the static tables implement the geometric chart rows

Rows read the exact LP entries indexed by each stage and direction.
Only the yes/no outcomes of the static large-gap comparisons are
needed; their values never depend on a point returned by the solver.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset

namespace KiwiLean.R412.Bump.Exact
open Threshold Shifts.Exact
open Adaptive Parameters

namespace Tables

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] [Fintype X]
  {N M m : ℕ} {aux : X → Prop} {b : ℝ} {S : Sheet X I B L E N}
  {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
  {T : Tables X I L E N m S.steps}

def gap (S : Sheet X I B L E N) (P : Parts X E) :=
  ∃ k, 10000*S.D ≤ |(S.ruler (P.edge k)).ρ (P.src k) - (S.ruler (P.edge k)).ρ (P.dst k)|

structure Matches (T : Tables X I L E N m S.steps)
    (J : S.Columns ↪ Fin m) (aux : X → Prop) (b : ℝ) : Prop where
  coor : T.coor = S.coor J
  vertices : T.vertices = univ.toList
  labels : T.labels.Models S.labels
  K : T.K = S.K
  b_eq : (T.b:ℝ) = b
  scale : T.scale = S.scale
  support : T.support = S.support
  routes : T.board.routes = S.atlas.choices
  parts : T.board.parts = S.parts
  trigger : ∀ x z p, T.board.trigger x z p = true ↔ aux z ∨ gap S (S.parts x z p)
  left : ∀ e, T.left e = (S.ruler e).left
  site : ∀ e, T.site e = (S.ruler e).site
  norm : ∀ e, (T.norm e:ℝ) = (S.ruler e).norm
  columns : ∀ j e, T.columns j e = S.axes J j e

namespace Matches

variable (H : T.Matches J aux b) (O : S.Aligned J aux b y C) (j : Fin (N+1))

include H

theorem lambda_eq (M : ℕ) : (T.lambda M:ℝ) = lam M b := by
  simp [lambda,lam,alpha,H.b_eq]

theorem strip_eq (e : E) : (T.strip y j e).Models (O.chain j e) := by
  refine ⟨H.left e,H.site e,H.norm e,?_,?_⟩
  · intro x z
    rw [strip,H.columns]
    rfl
  · intro i x
    rw [strip,H.columns]
    rfl

theorem board_eq {V : S.Layer J aux b M y j}
    (hp : V.table.parts = S.parts) (hc : V.chain = O.chain j) : T.board.Models V := by
  refine ⟨H.routes,H.parts.trans hp.symm,?_⟩
  intro x z p
  rw [hp,hc]
  exact H.trigger _ _ _

theorem normalized_eq [DecidableEq X] (e : E) :
    Scores (T.normalized M y j e)
      ((O.chain j e).eta (S.labels.onSupport (S.support e)) (O.hs j).le O.lam_pos O.pos S.K) := by
  have hs : 0 ≤ (T.scale j:ℝ) := by rw [H.scale]; exact (O.hs j).le
  have hl : 0 < (T.lambda M:ℝ) := by rw [H.lambda_eq]; exact O.lam_pos
  have hb : 0 < (T.b:ℝ) := by rw [H.b_eq]; exact O.pos
  have he := (H.strip_eq O j e).eta_eq (T.scale j) T.K
    (H.labels.onEdge (T.support e)) (T.lambda M) T.b hs hl hb
  rw [H.support] at he
  unfold normalized
  rw [H.support]
  simpa only [H.scale,H.K,H.lambda_eq,H.b_eq] using he

end Matches
end Tables
end KiwiLean.R412.Bump.Exact
