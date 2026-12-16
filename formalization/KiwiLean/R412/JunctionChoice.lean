import KiwiLean.R412.JunctionTable

/-!
# R412: the simultaneous incidence-respecting assignment

At every represented junction use a maximizing pair through the
junction with one of its actual incident edges. Everywhere else
any maximizing assignment can be used. This is a choice inside
the fixed catalogue, not a change to the tested family.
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
  (T : R.Trial) (H : R.LocalTests) (W : Series T.D (levels (Fintype.card X)) R.M)
  (σ : Grid X E R.b)

def Respects (D : C.Choice T H W σ) : Prop :=
  ∀ x, (∃ e, N.onPort e x) → N.onPort (C.edge (D.pick x)) x ∧
    D.pos x = R.amp*T.Bscore (C.edge (D.pick x)) x

theorem choose_one (ha : ∃ u, R.aux u) (x : X) :
    ∃ (p : C.Pick) (t : ℝ), R.atlas.tag x = p.1 ∧ 0 ≤ t ∧
      t ≤ ((C.panel p.1).tree T H).cost p.2.val.1 ∧
      (C.panel p.1).Realized T H W σ x p.2 t ∧
      ((∃ e, N.onPort e x) → N.onPort (C.edge p) x ∧
        ((C.panel p.1).oriented T H).toBase p.2.val.1 t = R.amp*T.Bscore (C.edge p) x) := by
  by_cases hx : ∃ e, N.onPort e x
  · obtain ⟨_,c,v,hv,rfl,f,hf,_⟩ := hx
    let P := C.panel c
    let Q := P.tree T H
    obtain ⟨a,b,t,hs,h⟩ := Q.touch_choice P.root P.spans (N.at_node T H W σ hv) hf
    let j : P.Pick := ⟨(f,a,b),hs⟩
    refine ⟨⟨c,j⟩,Q.tip f v,N.tag c v hv,?_,?_,⟨t,h⟩,
      fun _ => ⟨⟨c,v,hv,rfl,f,hf,rfl⟩,N.location T H W hv f⟩⟩
    · unfold SplitTree.tip
      split
      · exact Q.nn _
      · exact le_rfl
    change Q.tip f v ≤ Q.cost f
    unfold SplitTree.tip
    split
    · exact le_rfl
    exact Q.nn _
  obtain ⟨p,t,hn,hu,h⟩ := (C.panel (R.atlas.tag x)).choose_pick T H W σ ha x
  exact ⟨⟨R.atlas.tag x,p⟩,t,rfl,hn,hu,h,fun hh => (hx hh).elim⟩

theorem choose_all (ha : ∃ u, R.aux u) : ∃ D : C.Choice T H W σ, N.Respects T H W σ D := by
  choose p t htag hn hu hv hs using N.choose_one T H W σ ha
  exact ⟨⟨p,htag,t,hn,hu,hv⟩,hs⟩

end KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
