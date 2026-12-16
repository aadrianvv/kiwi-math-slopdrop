import KiwiLean.R412.ChartWord

/-!
# R412: the exact source star carried by every route word

Read the coordinates of the first block in both directions. Every
incident direction occurs with the starting label as its source.
All other sources are gates, and all destinations are the final
label or a gate. The assertions refer to literal list entries,
not to inequality or pseudometric comparisons.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan

variable {X B L E : Type*} {A : Atlas X B L} (P : StarPlan A E)
  {x y : X} {t : E × X × X} {c : B} {U : Finset L}

theorem mem_shortWord : t ∈ P.shortWord c x y ↔
    t.1 ∈ P.short c ∧ t.2.1 = P.project t.1 x ∧ t.2.2 = P.project t.1 y := by
  rcases t with ⟨e,u,v⟩
  simp [shortWord,leg,eq_comm]

theorem mem_block : t ∈ P.block c U x y ↔
    (t.1 ∈ P.short c ∨ ∃ l ∈ U, P.long l = t.1) ∧
      t.2.1 = P.project t.1 x ∧ t.2.2 = P.project t.1 y := by
  rw [block,List.mem_append,P.mem_shortWord]
  constructor
  · rintro (⟨he,h⟩|h)
    · exact ⟨.inl he,h⟩
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      exact ⟨.inr ⟨l,mem_toList.mp hl,rfl⟩,rfl,rfl⟩
  · rintro ⟨he|⟨l,hl,he⟩,hu,hv⟩
    · exact .inl ⟨he,hu,hv⟩
    · refine .inr (List.mem_map.mpr ⟨l,mem_toList.mpr hl,?_⟩)
      simp [leg,he,← hu,← hv]

variable [Fintype L] [DecidableEq L]

def incident (x : X) (e : E) :=
  e ∈ P.short (A.tag x) ∨ ∃ l ∈ StarData.outgoing A (A.tag x), P.long l = e

def From (x : X) (t : E × X × X) :=
  P.incident x t.1 ∧ t.2.1 = P.project t.1 x ∨ ∃ l, t.2.1 = P.project t.1 (A.gate l)

def To (y : X) (t : E × X × X) :=
  t.2.2 = P.project t.1 y ∨ ∃ l, t.2.2 = P.project t.1 (A.gate l)

theorem side_from {e : L} (he : A.graph.src e = A.tag x)
    (h : t ∈ P.side e x y) : P.From x t := by
  obtain ⟨ha,hx,_⟩ := P.mem_block.mp h
  left
  refine ⟨?_,hx⟩
  rw [incident,← he]
  exact ha.imp_right (fun ⟨l,hl,he'⟩ => ⟨l,(mem_erase.mp hl).2,he'⟩)

omit [DecidableEq L] in
theorem crosses_from {e : L} (he : A.graph.src e = A.tag x) (y : X) :
    P.From x (P.leg (P.long e) x y) :=
  .inl ⟨.inr ⟨e,by simp [StarData.outgoing,he],rfl⟩,rfl⟩

omit [DecidableEq L] in
theorem middle_entries {e f : L} {p : List L} (h : t ∈ P.middle e p f) :
    P.From x t ∧ P.To y t := by
  induction p generalizing e with
  | nil =>
    obtain ⟨_,hu,hv⟩ := P.mem_shortWord.mp h
    exact ⟨.inr ⟨A.rev e,hu⟩,.inr ⟨f,hv⟩⟩
  | cons l p ih =>
    simp only [middle,List.mem_append,List.mem_singleton] at h
    rcases h with (h|rfl)|h
    · obtain ⟨_,hu,hv⟩ := P.mem_shortWord.mp h
      exact ⟨.inr ⟨A.rev e,hu⟩,.inr ⟨l,hv⟩⟩
    · exact ⟨.inr ⟨l,rfl⟩,.inr ⟨A.rev l,rfl⟩⟩
    · exact ih h

theorem entries {r : Route L} (hp : A.path x y r) (ht : t ∈ P.word x y r) :
    P.From x t ∧ P.To y t := by
  cases r with
  | stay =>
    obtain ⟨hi,hu,hv⟩ := P.mem_block.mp ht
    exact ⟨.inl ⟨hi,hu⟩,.inl hv⟩
  | single e =>
    simp only [word,hop,List.mem_append,List.mem_singleton] at ht
    rcases ht with (h|rfl)|h
    · exact ⟨P.side_from hp.1 h,.inr ⟨e,(P.mem_block.mp h).2.2⟩⟩
    · exact ⟨P.crosses_from hp.1 y,.inl rfl⟩
    · exact ⟨.inr ⟨A.rev e,(P.mem_block.mp h).2.1⟩,.inl (P.mem_block.mp h).2.2⟩
  | many e p f =>
    simp only [word,start,stop,List.mem_append,List.mem_singleton] at ht
    rcases ht with ((h|rfl)|h)|(rfl|h)
    · exact ⟨P.side_from hp.1 h,.inr ⟨e,(P.mem_block.mp h).2.2⟩⟩
    · exact ⟨P.crosses_from hp.1 _,.inr ⟨A.rev e,rfl⟩⟩
    · exact P.middle_entries h
    · exact ⟨.inr ⟨f,rfl⟩,.inl rfl⟩
    · exact ⟨.inr ⟨A.rev f,(P.mem_block.mp h).2.1⟩,.inl (P.mem_block.mp h).2.2⟩

end KiwiLean.R412.StarPlan
