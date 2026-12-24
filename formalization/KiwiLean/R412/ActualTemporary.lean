import KiwiLean.R412.JunctionChoice

/-!
# R412: the temporary graph table of a selected assignment

At an internal junction use all and only its actual ports, with
their nominal positions. For a nonjunction the assigned edge is
the only membership. Coinciding positions are not identified;
each label retains its own graph vertex.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} (N : C.Junctions)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ)

def table : Temporary X E where
  onEdge e x := if ∃ g, N.onPort g x then N.onPort e x else C.edge (D.pick x) = e
  pos e x := if ∃ g, N.onPort g x then R.amp*T.Bscore e x else D.pos x
  length e := R.amp*T.length e
  shared e f x hne he hf := by
    by_cases h : ∃ g, N.onPort g x
    · rw [ite_eq_left h] at he ⊢
      exact N.onPort_nominal T H he
    rw [ite_eq_right h] at he hf
    exact (hne (he.symm.trans hf)).elim

theorem port {x : X} {e : E} (h : N.onPort e x) :
    (N.table D).onEdge e x ∧ (N.table D).pos e x = R.amp*T.Bscore e x := by
  have hh : ∃ g, N.onPort g x := ⟨e,h⟩
  simp [table,hh,h]

theorem single {x : X} (h : ¬∃ g, N.onPort g x) (e : E) :
    ((N.table D).onEdge e x ↔ C.edge (D.pick x) = e) ∧ (N.table D).pos e x = D.pos x := by
  simp [table,h]

theorem compatible (h : N.Respects T H W σ D) : D.Compatible (N.table D) := by
  have hm (x : X) : (N.table D).onEdge (C.edge (D.pick x)) x ∧
      (N.table D).pos (C.edge (D.pick x)) x = D.pos x := by
    by_cases hh : ∃ g, N.onPort g x
    · obtain ⟨he,hp⟩ := h x hh
      obtain ⟨ha,hb⟩ := N.port D he
      exact ⟨ha,hb.trans hp.symm⟩
    exact ⟨(N.single D hh _).1.mpr rfl,(N.single D hh _).2⟩
  refine ⟨fun x => (hm x).1,fun x => (hm x).2,fun c => ⟨N.node c,?_⟩⟩
  intro v e f hne he hf
  have hv : (C.panel c).internal v := ⟨e,f,hne,he,hf⟩
  have hu : N.onPort ((C.panel c).S.name e) (N.node c v) := ⟨c,v,hv,rfl,e,he,rfl⟩
  exact ⟨(N.port D hu).1,(N.port D hu).2.trans (N.location T H W hv e).symm⟩

end KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
