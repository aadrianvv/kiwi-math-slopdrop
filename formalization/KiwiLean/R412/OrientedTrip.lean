import KiwiLean.R412.TowardStep
import KiwiLean.R412.ChannelMap
import KiwiLean.R412.EdgeWindows

/-!
# R412: concatenating actual segments of the oriented star

Only vertices between distinct incident edges need a junction in
the temporary graph. In particular no point is required at the far
end of an artificial extension. Cost and affine shifts are handled
independently, so a chart reversal introduces no additive cost.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412

namespace Perturbation.ChannelMap

variable {E : Type*} {F : Type} (P : ChannelMap E F)

def toBase (e : F) (t : ℝ) := P.direction e * (t - P.shift e)

theorem isometry (e : F) (t w : ℝ) :
    |P.toBase e t-P.toBase e w| = |t-w| := by
  simp only [toBase,← mul_sub,sub_sub_sub_cancel_right,abs_mul,P.unit,one_mul]

end Perturbation.ChannelMap

namespace SplitTree
open Routing Perturbation

variable {X V E : Type*} {F : Type}
  (Q : SplitTree V F) (P : ChannelMap E F) (Y : Temporary X E)

def tip (e : F) (v : V) : ℝ := if Q.side e v then Q.cost e else 0

def loc (e : F) (v : V) := P.toBase e (Q.tip e v)

def JoinedAt (j : V → X) :=
  ∀ v e f, e ≠ f → Q.touches e v → Q.touches f v →
    Y.onEdge (P.name e) (j v) ∧ Y.pos (P.name e) (j v) = Q.loc P e v

theorem full_step {v w : V} {e : F} (h : Q.side e v ≠ Q.side e w) :
    |Q.loc P e v - Q.loc P e w| = Q.cost e := by
  rw [loc,loc,P.isometry,tip,tip]
  cases hv : Q.side e v <;> cases hw : Q.side e w <;>
    simp only [hv,hw,Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;>
    first | contradiction | simp [Q.nn]

variable [Fintype F] {Q P Y} {j : V → X}

theorem JoinedAt.traverse (H : Q.JoinedAt P Y j) {v w : V} {x y : X} {e f : F}
    (hne : e ≠ f) (hv : Q.touches e v) (hw : Q.touches f w)
    (hx : Y.onEdge (P.name e) x) (hy : Y.onEdge (P.name f) y)
    (he : Q.side e v = Q.side e w) (hf : Q.side f v = Q.side f w) :
    Y.Trip x y (|Y.pos (P.name e) x - Q.loc P e v| + pdist Q.metric v w +
      |Q.loc P f w - Y.pos (P.name f) y|) := by
  by_cases hvw : v = w
  · subst w
    obtain ⟨hv',hs⟩ := H v e f hne hv hw
    obtain ⟨hw',ht⟩ := H v f e hne.symm hw hv
    have hh := Temporary.Trip.segment (P.name e) hx hv'
      (.segment (P.name f) hw' hy (.stay y))
    rw [hs,ht,add_zero] at hh
    rwa [pdist_zero,add_zero]
  obtain ⟨g,hg,h⟩ := Q.step_towards hvw
  let z := Q.endAt g (Q.side g w)
  have hz : Q.side g z = Q.side g w := Q.side_endAt _ _
  have ge : g ≠ e := by rintro rfl; contradiction
  have gf : g ≠ f := by rintro rfl; contradiction
  obtain ⟨hy',hu⟩ := H v e g ge.symm hv hg
  obtain ⟨hx',ht⟩ := H v g e ge hg hv
  obtain ⟨hk,hd⟩ := Q.towards_drop hg h
  have hf' : Q.side f z = Q.side f w := by
    rw [← hf]
    rcases hg with rfl|rfl
    · exact Q.side_other_end gf.symm _ false
    · exact Q.side_other_end gf.symm _ true
  have hh := H.traverse gf (Q.touches_end g (Q.side g w)) hw hx' hy hz hf'
  rw [ht,Q.full_step P (show Q.side g v ≠ Q.side g z by rw [hz]; exact h)] at hh
  have hm := Temporary.Trip.segment (P.name e) hx hy' hh
  rw [hu,← hd,← add_assoc] at hm
  exact hm
termination_by Q.remaining v w
decreasing_by exact hk

end SplitTree
end KiwiLean.R412
