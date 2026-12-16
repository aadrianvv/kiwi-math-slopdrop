import KiwiLean.R412.StarBound
import KiwiLean.R412.SidePairs

/-!
# R412: the static chart hypotheses reduce to local checks

Only stays and a single oriented link require a side check. The
first and last blocks of a longer chart are subwords of such single
hops; every middle entry is between gates. The chart identities,
start-star relation, bound and auxiliary endpoint clause follow
from the actual lists.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan
open Adaptive

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] {N : ℕ}
  {S : Sheet X I B L E N} (V : StarPlan S.atlas E)

def LocalSides :=
  ∀ x y o, S.atlas.path x y (localRoute o) → S.Sides (V.parts x y (localRoute o))

theorem start_ends (hg : V.GateEnds) (e : L) (x : X) : S.LastEnds (V.start e x) := by
  intro t ht
  simp only [start,List.mem_append,List.mem_singleton] at ht
  rcases ht with h|rfl
  · rw [(V.mem_block.mp h).2.2]
    exact hg _ e
  · exact hg _ (S.atlas.rev e)

theorem stop_ends (hg : V.GateEnds) (e : L) (y : X) : S.FirstEnds (V.stop e y) := by
  intro t ht
  simp only [stop,List.mem_append,List.mem_singleton] at ht
  rcases ht with rfl|h
  · exact hg _ e
  · rw [(V.mem_block.mp h).2.1]
    exact hg _ (S.atlas.rev e)

omit [Fintype L] [DecidableEq L] in
theorem middle_ends (hg : V.GateEnds) (e : L) (p : List L) (f : L) :
    S.FirstEnds (V.middle e p f) ∧ S.LastEnds (V.middle e p f) := by
  suffices hh : ∀ t ∈ V.middle e p f,
      (S.ruler t.1).endpoint t.2.1 ∧ (S.ruler t.1).endpoint t.2.2 from
    ⟨fun _ h => (hh _ h).1,fun _ h => (hh _ h).2⟩
  induction p generalizing e with
  | nil =>
    intro t h
    obtain ⟨_,hu,hv⟩ := V.mem_shortWord.mp h
    rw [hu,hv]
    exact ⟨hg _ (S.atlas.rev e),hg _ f⟩
  | cons l p ih =>
    intro t h
    simp only [middle,List.mem_append,List.mem_singleton] at h
    rcases h with (h|rfl)|h
    · obtain ⟨_,hu,hv⟩ := V.mem_shortWord.mp h
      rw [hu,hv]
      exact ⟨hg _ (S.atlas.rev e),hg _ l⟩
    · exact ⟨hg _ l,hg _ (S.atlas.rev l)⟩
    · exact ih _ _ h

theorem sides (hg : V.GateEnds) (hl : V.LocalSides)
    (x y : X) (p : Route L) (hp : S.atlas.path x y p) : S.Sides (V.parts x y p) := by
  cases p with
  | stay => exact hl x y none hp
  | single e => exact hl x y (some e) hp
  | many e p f =>
    have h₁ := (S.sides_iff (V.hop e x (S.atlas.head e))).mp
      (hl x _ (some e) ⟨hp.1,(S.atlas.head_tag _).symm⟩)
    have h₂ := (S.sides_iff (V.hop f (S.atlas.gate f) y)).mp
      (hl _ y (some f) ⟨(S.atlas.gate_tag _).symm,hp.2.1⟩)
    rw [hop,List.pairwise_append] at h₁
    rw [hop,List.append_assoc,List.pairwise_append] at h₂
    obtain ⟨hs,ht⟩ := V.middle_ends hg e p f
    apply (S.sides_iff _).mpr
    exact Sheet.splice_many h₁.1 h₂.2.1 (V.start_ends hg e x) hs ht (V.stop_ends hg f y)

theorem discipline [Fintype E] {b : ℝ} {aux : X → Prop}
    (he : S.parts = V.parts) (hg : V.GateEnds) (hu : V.AuxEnds aux) (hl : V.LocalSides)
    (ha : ∀ x y, ∃ p, S.atlas.path x y p)
    (hb : (allowance (Fintype.card E) (Fintype.card L) : ℝ) ≤ b) :
    S.Discipline aux b := by
  refine ⟨ha,fun x y p hp => ?_,fun x y p hp => ?_,fun x y p hp hx => ?_,
    fun x y p hp z q hq => ?_⟩
  · rw [he]
    exact le_trans (by exact_mod_cast V.word_bound x y (mem_filter.mp hp).1) hb
  · rw [he]
    exact V.sides hg hl x y p (mem_filter.mp hp).2
  · rw [he]
    exact V.auxiliary hg hu (mem_filter.mp hp).2 hx
  · rw [he]
    exact V.shared hg (mem_filter.mp hp).2 (mem_filter.mp hq).2

end KiwiLean.R412.StarPlan
