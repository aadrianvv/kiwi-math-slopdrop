import KiwiLean.R412.CatalogueProjection
/-!
# R412: the solver really produces the required report

The LP witness occurs only in the proof. Each successful prefix
returns the point, the tower, the rational joint metric and all
initial scores for one common geometric trial. The terminal table
is not replaced by a metric of a different realization.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 350000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme.Catalogue
open Adaptive Adaptive.ExactLP Bump Bump.Exact Perturbation Perturbation.Exact PrivateGrid

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [DecidableEq B] [DecidableEq E] [DecidableEq X] (C : R.Catalogue)
    {raw : E → X → ℚ} {u : X → Bool} (hr : ∀ e x, (raw e x:ℝ) = (R.ruler e).ρ x)
    (hu : ∀ x, u x = true ↔ R.aux x)
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Interpolation R.graph Y} {T : Host Y E} (H : R.LocalTests)
    (G : R.sheet.Data F R.b) (U : R.sheet.Transport F T) (x : X)

variable [DecidableEq (R.sheet.Rows (m := R.sheet.size))]

include H G U hr hu in
theorem generate_spec {w : Program.Tape R} {s : R.Output}
    (hs : C.generate raw u x w = some s) :
    s.charge ≤ Program.limit R ∧ ∃ A : R.Trial, A.Explains s := by
  let _ : Nonempty X := ⟨x⟩
  have hp := Program.supplies H G x
  unfold SuppliesKit at hp
  have hb := H.toChecks.bits x
  have hd := R.sheet.size_pos
  have ho : ∀ i : R.sheet.Rows (m := R.sheet.size), i ∈ univ.toList := by simp
  obtain ⟨v,hv,hbase⟩ := U.witness G
  have ep : R.tables.coor = R.sheet.coor R.sheet.indices := rfl
  have ev : R.tables.vertices = univ.toList := rfl
  rw [← ep,← ev] at hp
  rw [← ep] at hv
  obtain ⟨p,r,he,hf,rfl⟩ := ((C.menu raw u).generate_iff R.tables (l := levels (Fintype.card X))
    (P := R.sheet.matrix R.sheet.indices) (o := univ.toList) (b := Tests.blockBits R.enc)
    (x := x) (hm := Program.pos R x) (u := w)).mp hs
  obtain ⟨hy,hprec,hcost,q,hq,hout⟩ := hp.solved_full ho
    (R.sheet.boxed R.sheet.indices) hb hbase hv hd (x := x) (hm := Program.pos R x)
    (T := Program.steps R) (u := w) he
  rw [R.sheet.rows_card] at hprec
  rw [length_toList,card_univ,R.sheet.rows_card] at hcost
  have hrq : r = q := Option.some.inj (hf.symm.trans hq)
  subst q
  obtain ⟨K,V,O,D,hw,h0,ht,hn,hh,hj,hz⟩ :=
    H.tables_match.terminal_passed (V := R.plan) rfl (D := R.D) (raw := raw)
      (by rw [Rat.cast_natCast]; rfl) hr H.paths hout
  have hzero : ∀ a b, pdist (V.previous 0) a b = 0 := fun _ _ => by rw [h0]; rfl
  let A : R.Trial := ⟨p.x,V,hy,hprec,K,O,hw,hzero,hh,D,hj⟩
  exact ⟨hcost,A,⟨rfl,ht,ht.symm ▸ hn,hz,C.reads hr hu A H⟩⟩

#print axioms generate_spec
end KiwiLean.R412.Routing.Scheme.Catalogue
