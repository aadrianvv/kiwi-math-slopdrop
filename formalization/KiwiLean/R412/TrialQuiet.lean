import KiwiLean.R412.InitialRoute
import KiwiLean.R412.ForestScore

/-!
# R412: the explicit forbidden sets and the prefix bound

The remote test reads only the coarse projections of a label and
a gate. It is not a test of the realized perturbed scores. Pinning
to a remote gate and the auxiliary status of gates are explicit
local assumptions on these projections and the declared zero pairs.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] (R : Scheme X J I B L E)

def remote (l : L) (x : X) :=
  let f := R.ruler (R.plan.long l)
  10000*R.D ≤ |f.ρ x - f.ρ (R.atlas.gate l)|

def forbidden (e : E) : Finset X :=
  univ.filter (fun x => R.aux x ∨ x ∉ R.support e ∨
    ∃ l, R.atlas.graph.src l = R.atlas.tag x ∧ e ≠ R.plan.long l ∧ R.remote l x)

omit [DecidableEq L] [Fintype J] [Fintype I] [Nonempty I] [Fintype E] in
theorem mem_forbidden {x : X} {e : E} : x ∈ R.forbidden e ↔
    R.aux x ∨ x ∉ R.support e ∨
    ∃ l, R.atlas.graph.src l = R.atlas.tag x ∧ e ≠ R.plan.long l ∧ R.remote l x := by
  simp only [forbidden,mem_filter,mem_univ,true_and]

structure Pins : Prop where
  gate : ∀ l, R.aux (R.atlas.gate l)
  tie : ∀ l x, R.atlas.graph.src l = R.atlas.tag x → R.remote l x →
    R.plan.pinned (S := R.sheet) l x

variable {R} [DecidableEq X] (T : R.Trial) (H : R.LocalTests)

namespace Trial

variable {r : ℝ} {x z : X} {p : Route L}

theorem quiet_iff : R.plan.Quiet T.Bscore x z p r ↔
    ∀ i, T.O.legDiff R.T₀ (R.plan.parts x z p) i ≤ r := by
  constructor
  · intro h i
    exact h _ (List.get_mem (R.plan.word x z p) i)
  intro h t ht
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
  exact h i

include H

theorem aux_bound (hp : p ∈ R.atlas.choices x z) (hz : R.aux z) (hr : 0 ≤ r)
    (h : R.plan.Quiet T.Bscore x z p r) : pdist T.D x z ≤ r :=
  (T.eight H hp (.inr (.inl hz))).trans
    (peak_le hr (fun i _ => T.quiet_iff.mp h i))

theorem projected_score (e : E) (x : X) : T.Bscore e (R.plan.project e x) = T.Bscore e x := by
  rcases H.incidence.subs e x with hh|hh
  · rw [hh]
  exact (T.O.score_tied e H.flats (H.T_large.2 e) hh).symm

theorem pinned_score {l : L} (h : R.plan.pinned (S := R.sheet) l x) (e : E)
    (he : R.plan.incident x e) (hne : e ≠ R.plan.long l)
    (hl : R.atlas.graph.src l = R.atlas.tag x) :
    T.Bscore e x = T.Bscore e (R.atlas.gate l) := by
  have hi : R.plan.incident (R.atlas.gate l) e := by
    rw [StarPlan.incident,R.atlas.gate_tag,hl]
    exact he
  rcases h e hi hne with hx|hx
  · exact congrArg (T.Bscore e) hx
  exact T.O.score_tied e H.flats (H.T_large.2 e) hx

theorem exit {g : E} (U : R.Pins) (hg : R.plan.incident x g)
    (hz : z ∈ R.forbidden g) (ha : ¬ R.aux z) :
    R.plan.Exit T.Bscore x g (2*R.b*R.T₀*pdist T.D x z) := by
  obtain ⟨p,hp,hq⟩ := T.best_scores H x z
  have hr : 0 ≤ 2*R.b*R.T₀*pdist T.D x z := by
    have := H.T_large.1
    have := pdist_nn T.D x z
    positivity
  refine StarPlan.initial_route (T.projected_score H) hr hg ?gate ?forb (mem_filter.mp hp).2 ?quiet
  case quiet =>
    rw [T.quiet_iff]
    exact fun i => (hq i).trans_eq (by ring)
  case gate =>
    intro l f he
    rw [← T.projected_score H _ (R.atlas.gate l),R.plan.flat l f he,T.projected_score H]
  case forb =>
    intro hi
    obtain ⟨l,hl,hne,hrem⟩ := ((R.mem_forbidden.mp hz).resolve_left ha).resolve_left
      (not_not.mpr (H.incidence.covers _ _ hi))
    exact ⟨l,hl,hne,fun e he hn => T.pinned_score H (U.tie l z hl hrem) e he hn hl⟩

end Trial
end KiwiLean.R412.Routing.Scheme
