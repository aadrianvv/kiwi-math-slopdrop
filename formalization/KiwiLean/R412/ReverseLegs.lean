import KiwiLean.R412.ReverseWord

/-!
# R412: the reverse word retains every variable and every gap

Use the exact finite route in the opposite direction. No
normalization or triangle inequality enters the reversal.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan

variable {X B L E : Type*} [Fintype L] [DecidableEq L] {A : Atlas X B L}
  (V : StarPlan A E) {x z : X} {p : Route L}

theorem exchanged_side (e : L) (x z : X) :
    (V.side e x z).exchanged = V.side e z x := V.exchanged_block ..

theorem exchanged_start (e : L) (x : X) :
    (V.start e x).exchanged.Perm (V.stop (A.rev e) x) := by
  rw [start,ChartWord.exchanged_append,exchanged_side,stop,V.reverse,A.rev_rev,
    Atlas.head,Atlas.head,A.rev_rev]
  exact List.perm_append_comm

theorem exchanged_stop (e : L) (x : X) :
    (ChartWord.exchanged (V.stop e x)).Perm (V.start (A.rev e) x) := by
  rw [stop,ChartWord.exchanged_append,exchanged_side,start,V.reverse,
    Atlas.head,Atlas.head,A.rev_rev]
  exact List.perm_append_comm

theorem exchanged_word (h : A.path x z p) :
    (V.word x z p).exchanged.Perm (V.word z x (A.backwards p)) := by
  cases p with
  | stay =>
    change A.tag x = A.tag z at h
    rw [word,Atlas.backwards,word,staying,exchanged_block,staying,h]
  | single e =>
    rw [word,Atlas.backwards,word,hop,hop,V.reverse,A.rev_rev,
      Atlas.head,Atlas.head,A.rev_rev]
    exact ChartWord.reverse_three (V.exchanged_side ..) rfl
      (List.Perm.of_eq (V.exchanged_side ..))
  | many e t f =>
    rw [word,Atlas.backwards,word,ChartWord.exchanged_append,ChartWord.exchanged_append]
    refine (((V.exchanged_start e x).append (V.exchanged_middle h.2.2)).append
      (V.exchanged_stop f z)).trans ?_
    exact List.perm_append_comm.trans (by
      rw [List.append_assoc]
      exact List.perm_append_comm.append_left _)

theorem reverse_cost (h : A.path x z p) (g : E → PseudoMetricSpace X) :
    (V.parts z x (A.backwards p)).cost g = (V.parts x z p).cost g := by
  rw [parts,parts,ChartWord.parts_cost,ChartWord.parts_cost,← ChartWord.exchanged_cost (V.word x z p)]
  exact ((V.exchanged_word h).symm.map _).sum_eq

theorem reverse_leg (h : A.path x z p) (i : Fin (V.parts x z p).n) :
    let U := V.parts x z p
    let W := V.parts z x (A.backwards p)
    ∃ j : Fin W.n, W.edge j = U.edge i ∧ W.src j = U.dst i ∧ W.dst j = U.src i := by
  have hh : ChartWord.swapLeg ((V.word x z p).get i) ∈ (V.word x z p).exchanged :=
    List.mem_map_of_mem (List.get_mem ..)
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((V.exchanged_word h).mem_iff.mp hh)
  have he := congrArg Prod.fst hj
  have hx := congrArg (fun t => t.2.1) hj
  have hz := congrArg (fun t => t.2.2) hj
  exact ⟨j,he,hx,hz⟩

end KiwiLean.R412.StarPlan
