import KiwiLean.R412.StarRecords

/-!
# R412: the exact word of the reverse comparison

Reverse an enumerated route without any shortening. Even though
the star blocks need not be traversals, one single permutation
swaps every leg endpoint and preserves multiplicities. This is
needed to apply the suppression mask at either vertex of a pair.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412

variable {X B L E : Type*}

namespace Atlas

variable (A : Atlas X B L)

def backwards : Route L → Route L
  | .stay => .stay
  | .single e => .single (A.rev e)
  | .many e p f => .many (A.rev f) (p.reverse.map A.rev) (A.rev e)

theorem legal_snoc {e f k : L} {p : List L}
    (h : Interior.legal A.graph.next e p f) (h' : A.graph.next f k) :
    Interior.legal A.graph.next e (p ++ [f]) k := by
  induction p generalizing e with
  | nil => exact ⟨h,h'⟩
  | cons a p ih => exact ⟨h.1,ih h.2⟩

theorem rev_next {e f : L} (h : A.graph.next e f) :
    A.graph.next (A.rev f) (A.rev e) := by
  simp only [Links.next,A.dst_rev,A.src_rev]
  exact ⟨h.1.symm,Ne.symm h.2⟩

theorem backwards_legal {e f : L} {p : List L} (h : Interior.legal A.graph.next e p f) :
    Interior.legal A.graph.next (A.rev f) (p.reverse.map A.rev) (A.rev e) := by
  induction p generalizing e with
  | nil => exact A.rev_next h
  | cons a p ih =>
    rw [List.reverse_cons,List.map_append,List.map_singleton]
    exact A.legal_snoc (ih h.2) (A.rev_next h.1)

theorem backwards_path {x z : X} {p : Route L} (h : A.path x z p) :
    A.path z x (A.backwards p) := by
  cases p with
  | stay => exact Eq.symm h
  | single e => exact ⟨(A.src_rev e).trans h.2,(A.dst_rev e).trans h.1⟩
  | many e p f => exact ⟨(A.src_rev f).trans h.2.1,(A.dst_rev e).trans h.1,
      A.backwards_legal h.2.2⟩

theorem backwards_choice [Fintype L] [DecidableEq L] {x z : X} {p : Route L}
    (h : p ∈ A.choices x z) : A.backwards p ∈ A.choices z x := by
  obtain ⟨hp,hq⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨?_,A.backwards_path hq⟩
  rw [Route.mem_candidates] at hp ⊢
  cases p <;> simpa only [backwards,Route.length,List.length_map,List.length_reverse] using hp

end Atlas

namespace ChartWord

def swapLeg (t : E × X × X) := (t.1,t.2.2,t.2.1)

def exchanged (p : ChartWord X E) : ChartWord X E := p.map swapLeg

theorem exchanged_append (p q : ChartWord X E) :
    (p ++ q).exchanged = p.exchanged ++ q.exchanged := List.map_append

theorem exchanged_cost (p : ChartWord X E) (g : E → PseudoMetricSpace X) :
    p.exchanged.cost g = p.cost g := by
  unfold cost exchanged
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun _ _ => pdist_sym ..))

theorem reverse_three {p q r p' q' r' : ChartWord X E}
    (hp : p.exchanged = p') (hq : q.exchanged = q') (hr : r.exchanged.Perm r') :
    (p ++ q ++ r).exchanged.Perm (r' ++ q' ++ p') := by
  rw [exchanged_append,exchanged_append,hp,hq]
  exact ((List.Perm.refl _).append hr).trans
    (List.perm_append_comm.trans (by
      rw [List.append_assoc]
      exact (List.perm_append_comm.append_left _)))

end ChartWord

namespace StarPlan

variable {A : Atlas X B L} (V : StarPlan A E)

theorem exchanged_short (c : B) (x z : X) :
    (V.shortWord c x z).exchanged = V.shortWord c z x := by
  rw [shortWord,ChartWord.exchanged,List.map_map]
  rfl

theorem exchanged_block (c : B) (U : Finset L) (x z : X) :
    (V.block c U x z).exchanged = V.block c U z x := by
  rw [block,ChartWord.exchanged_append,exchanged_short,ChartWord.exchanged,List.map_map]
  rfl

theorem exchanged_turn {e f : L} (h : A.graph.next e f) :
    (V.turn e f).exchanged = V.turn (A.rev f) (A.rev e) := by
  rw [turn,turn,exchanged_short,A.dst_rev,h.1,Atlas.head,Atlas.head,A.rev_rev]

theorem middle_snoc (e : L) (p : List L) (f k : L) :
    V.middle e (p ++ [f]) k =
      V.middle e p f ++ [V.leg (V.long f) (A.gate f) (A.head f)] ++ V.turn f k := by
  induction p generalizing e with
  | nil => rfl
  | cons a p ih =>
    rw [List.cons_append,middle,ih,middle]
    simp only [List.append_assoc]

theorem exchanged_middle {e f : L} {p : List L} (h : Interior.legal A.graph.next e p f) :
    (V.middle e p f).exchanged.Perm (V.middle (A.rev f) (p.reverse.map A.rev) (A.rev e)) := by
  induction p generalizing e with
  | nil => exact List.Perm.of_eq (V.exchanged_turn h)
  | cons a p ih =>
    rw [middle,List.reverse_cons,List.map_append,List.map_singleton,middle_snoc]
    refine ChartWord.reverse_three (V.exchanged_turn h.1) ?_ (ih h.2)
    rw [V.reverse,Atlas.head,Atlas.head,A.rev_rev]
    rfl

end StarPlan
end KiwiLean.R412
