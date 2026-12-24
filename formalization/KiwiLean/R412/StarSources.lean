import KiwiLean.R412.StarSupport
import KiwiLean.R412.SheetTable

/-!
# R412: the common starting star and auxiliary endpoints

A direction that starts in a non-gate slot appears with the same
source in every legal chart starting at that label. A gate slot
has an actual endpoint as its source. Consequently both the start
and auxiliary premises of the suppression table hold for the
literal projected word construction.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan
open Adaptive

variable {X B L E : Type*} [Fintype L] [DecidableEq L] {A : Atlas X B L}
  (P : StarPlan A E) {x y : X} {r : Route L} {e : E}

theorem split_incident {l : L} (h : A.graph.src l = A.tag x) (hi : P.incident x e) :
    P.leg e x (A.gate l) ∈ P.side l x (A.gate l) ∨ e = P.long l := by
  by_cases he : e = P.long l
  · exact .inr he
  left
  apply P.mem_block.mpr
  refine ⟨?_,rfl,rfl⟩
  rw [h]
  exact hi.imp_right fun ⟨f,hf,he'⟩ =>
    ⟨f,mem_erase.mpr ⟨fun hfl => he (he'.symm.trans (congrArg P.long hfl)),hf⟩,he'⟩

theorem appears (hp : A.path x y r) (hi : P.incident x e) :
    ∃ z, (e,P.project e x,z) ∈ P.word x y r := by
  cases r with
  | stay =>
    exact ⟨P.project e y,P.mem_block.mpr ⟨hi,rfl,rfl⟩⟩
  | single l =>
    simp only [word,hop,List.mem_append,List.mem_singleton]
    rcases P.split_incident hp.1 hi with h|rfl
    · exact ⟨_,.inl (.inl h)⟩
    · exact ⟨_,.inl (.inr rfl)⟩
  | many l p f =>
    simp only [word,start,List.mem_append,List.mem_singleton]
    rcases P.split_incident hp.1 hi with h|rfl
    · exact ⟨_,.inl (.inl (.inl h))⟩
    · exact ⟨_,.inl (.inl (.inr rfl))⟩

variable {I : Type*} {N : ℕ} {S : Sheet X I B L E N} (V : StarPlan S.atlas E)

def GateEnds := ∀ e l, (S.ruler e).endpoint (V.project e (S.atlas.gate l))

def AuxEnds (aux : X → Prop) := ∀ e x, aux x → (S.ruler e).attached (V.project e x)

theorem shared (hg : GateEnds V) {z : X} {q : Route L} (hp : S.atlas.path x y r)
    (hq : S.atlas.path x z q) : S.Start (V.parts x y r) (V.parts x z q) := by
  intro i
  let t := (V.word x z q).get i
  change (S.ruler t.1).endpoint t.2.1 ∨ _
  have ht : t ∈ V.word x z q := List.get_mem _ _
  rcases (V.entries hq ht).1 with ⟨he,hx⟩|⟨l,hl⟩
  · right
    obtain ⟨w,hw⟩ := V.appears hp he
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hw
    refine ⟨j,?_⟩
    change t.1 = ((V.word x y r).get j).1 ∧ t.2.1 = ((V.word x y r).get j).2.1
    rw [hj]
    exact ⟨rfl,hx⟩
  · left
    rw [hl]
    exact hg _ l

theorem auxiliary (hg : GateEnds V) {aux : X → Prop} (hu : AuxEnds V aux)
    (hp : S.atlas.path x y r) (ha : aux y) : S.Ends (V.parts x y r) := by
  intro i
  let t := (V.word x y r).get i
  change (S.ruler t.1).attached t.2.2
  have ht : t ∈ V.word x y r := List.get_mem _ _
  rcases (V.entries hp ht).2 with hy|⟨l,hl⟩
  · rw [hy]
    exact hu _ _ ha
  · exact ⟨_,hg _ l,.inl hl⟩

end KiwiLean.R412.StarPlan
