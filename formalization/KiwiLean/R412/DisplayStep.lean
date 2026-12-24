import KiwiLean.R412.PanelDisplay

/-!
# R412: the displayed projection is stable along supported paths

An unflagged graph edge has both assignments on one panel. The
entire vector bound, applied to the two endpoints of a cut, gives
the projection bound. Across a seam both assignments are forced
onto the same link, with the exact common-channel score.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412

theorem SplitTree.project_step {V F : Type*} [Fintype F] (Q : SplitTree V F)
    {p q : V → ℝ} {M : ℝ} (h : ∀ v, |p v-q v| ≤ M) (f : F) :
    |Q.project f p-Q.project f q| ≤ M := by
  unfold project
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (h (Q.u f)),abs_le.mp (h (Q.v f))]

namespace Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {c : B} {C : R.Catalogue}
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} {x y : X}

theorem Panel.Realized.display_step {P : R.Panel c} {p q : P.Pick} {t w : ℝ}
    (hx : P.Realized T H W σ x p t) (hy : P.Realized T H W σ y q w)
    (ht : R.atlas.tag x = c) (hu : R.atlas.tag y = c) (ha : R.graph.Adj x y) (e : E) :
    |P.display T H p t e-P.display T H q w e| ≤ R.U := by
  by_cases hh : ∃ f, P.S.name f = e
  · obtain ⟨f,rfl⟩ := hh
    let Q := P.tree T H
    have hp : Q.point P.o P.leaf (P.values T H W σ x) (Q.onEdge p.val.1 t) := ⟨_,_,hx⟩
    have hq : Q.point P.o P.leaf (P.values T H W σ y) (Q.onEdge q.val.1 w) := ⟨_,_,hy⟩
    have hs (g : P.F) : |P.values T H W σ x g-P.values T H W σ y g| ≤ R.amp*(2*R.T₀)+R.lip :=
      T.sample_step H W σ (P.oriented T H) ha (f := g)
        ⟨H.incidence.covers x _ (P.S.active x ht g),H.incidence.covers y _ (P.S.active y hu g)⟩
    have ha' := sum_le_sum (s := univ) (fun g _ => hs g)
    rw [sum_const,card_univ,nsmul_eq_mul] at ha'
    rw [P.display_eq,P.display_eq,ChannelMap.isometry]
    refine (Q.project_step (Q.point_close hp hq) _).trans ?_
    have hb := H.edge_cost ((Nat.cast_le.mpr P.edge_count).trans H.edge_count)
    linarith
  rw [Panel.display,Panel.display,dite_eq_right hh,dite_eq_right hh,sub_self,abs_zero]
  exact R.U_nonneg

namespace Catalogue.Choice

variable (D : C.Choice T H W σ)

def display (e : E) (x : X) :=
  (C.panel (D.pick x).1).display T H (D.pick x).2 (D.t x) e

theorem display_self (x : X) : D.display (C.edge (D.pick x)) x = D.pos x :=
  (C.panel (D.pick x).1).display_self T H _ _

theorem assigned_of_open {e : E} (h : D.display e x ∈ Set.Ioo 0 (R.amp*T.length e)) :
    C.edge (D.pick x) = e :=
  (C.panel (D.pick x).1).assigned_of_open T H h

theorem slice (ht : R.atlas.tag x = c) :
    ∃ p, D.pick x = ⟨c,p⟩ ∧ (C.panel c).Realized T H W σ x p (D.t x) := by
  rw [← ht,D.tag]
  exact ⟨_,rfl,D.valid x⟩

theorem display_step (U : R.Pins) (K : R.Collars) (ha : R.graph.Adj x y) {e : E}
    (h : R.atlas.tag x = R.atlas.tag y ∨
      ∃ l, R.atlas.path x y (.single l) ∧ R.plan.long l = e) :
    |D.display e x - D.display e y| ≤ R.U := by
  by_cases ht : R.atlas.tag x = R.atlas.tag y
  · obtain ⟨p,hp,hx⟩ := D.slice ht
    obtain ⟨q,hq,hy⟩ := D.slice (x := y) rfl
    rw [display,display,hp,hq]
    exact hx.display_step hy ht rfl ha e
  obtain ⟨l,hl,rfl⟩ := h.resolve_left ht
  have hp : R.atlas.path y x (.single (R.atlas.rev l)) :=
    ⟨(R.atlas.src_rev _).trans hl.2,(R.atlas.dst_rev _).trans hl.1⟩
  obtain ⟨hx,hx'⟩ := D.forced U K (H.edge_near ha) ht hl
  obtain ⟨hy,hy'⟩ := D.forced U K (H.edge_near ha.symm) (Ne.symm ht) hp
  rw [R.plan.reverse] at hy hy'
  have hu := (D.display_self x).trans hx'
  have hv := (D.display_self y).trans hy'
  rw [hx] at hu
  rw [hy] at hv
  rw [hu,hv]
  have hs := T.sample_step H W σ (ChannelMap.identity E) ha (f := R.plan.long l)
    ⟨H.incidence.covers x _ (.inr ⟨l,mem_filter.mpr ⟨mem_univ _,hl.1⟩,rfl⟩),
      H.incidence.covers y _ (.inr ⟨R.atlas.rev l,mem_filter.mpr ⟨mem_univ _,hp.1⟩,R.plan.reverse l⟩)⟩
  apply hs.trans
  have hb := H.edge_cost T.O.one
  linarith [(abs_nonneg _).trans hs]

end Catalogue.Choice
end Routing.Scheme
end KiwiLean.R412
