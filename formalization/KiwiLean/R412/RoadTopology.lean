import KiwiLean.R412.RoadCourse

/-!
# R412: the combinatorial skeleton after tour installation

The reordering does not move internal junctions. The oriented
courses still start and end at their prescribed ports, without
repetitions, and two different edges can meet only at a port of
both. All labels, including ties, occur on the resulting courses.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Course

variable {X : Type*} {V : Course X} {x : X}

theorem first_port (h : 0 < V.n) (hx : V.group 0 = [x]) :
    ∃ t, V.order = x :: t := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [order,hi,List.range_succ_eq_map]
  simp [hx]

theorem last_port {i : ℕ} (h : i+1 = V.n) (hx : V.group i = [x]) :
    ∃ t, V.order = t ++ [x] := by
  rw [order,← h,List.range_succ,List.map_append,List.map_singleton,List.flatten_append,hx]
  exact ⟨((List.range i).map V.group).flatten,by simp⟩

end KiwiLean.R412.Routing.Course
namespace KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} {N : C.Junctions}
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ)
  (P : ∀ e, N.Road e) (V : E → Course X)

structure Skeleton : Prop where
  mem : ∀ e x, x ∈ (V e).order ↔ (N.table D).onEdge e x
  distinct : ∀ e, (V e).order.Nodup
  start : ∀ e, ∃ t, (V e).order = (R.ruler e).left :: t
  finish : ∀ e, (P e).internal = true → ∃ t, (V e).order = t ++ [(R.ruler e).right]
  meet : ∀ e f, e ≠ f → ∀ x, x ∈ (V e).order → x ∈ (V f).order → N.onPort e x ∧ N.onPort f x
  covers : ∀ x, ∃ e, x ∈ (V e).order

theorem skeleton (A : D.Compatible (N.table D)) (h : ∀ e, (P e).Fits D)
    (hv : ∀ e, (h e).course.Reordered (V e)) : Skeleton D P V := by
  have hm (e : E) (x : X) : x ∈ (V e).order ↔ (N.table D).onEdge e x :=
    (hv e).order.mem_iff.symm.trans ((h e).mem x)
  refine ⟨hm,fun e => (h e).nodup.perm (hv e).order,?_,?_,?_,fun x =>
    ⟨_,(hm _ x).mpr (A.member x)⟩⟩
  · intro e
    have hh := (hv e).groups 0
    rw [(h e).start.2] at hh
    exact Course.first_port (by rw [(hv e).count]; exact (h e).start.1)
      (List.perm_singleton.mp hh.symm)
  · intro e he
    obtain ⟨i,hi,hx⟩ := (h e).finish he
    have hh := (hv e).groups i
    rw [hx] at hh
    exact Course.last_port (hi.trans (hv e).count.symm) (List.perm_singleton.mp hh.symm)
  intro e f he x hx hy
  have hu := (hm _ _).mp hx
  have hw := (hm _ _).mp hy
  by_cases hh : ∃ g, N.onPort g x
  · simp only [table,ite_eq_left hh] at hu hw
    exact ⟨hu,hw⟩
  exact (he (((N.single D hh _).1.mp hu).symm.trans ((N.single D hh _).1.mp hw))).elim

end KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
