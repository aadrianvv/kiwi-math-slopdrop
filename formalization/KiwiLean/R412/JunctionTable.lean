import KiwiLean.R412.TouchChoice
import KiwiLean.R412.ShapeSample

/-!
# R412: the static junction table

Only vertices where two distinct chart edges meet require a common
label. The checks use tags, the declared tied sites and the terminal
flags. A junction is auxiliary, so its score uses no private noise.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {c : B} (P : R.Panel c) (C : R.Catalogue)

def Panel.internal (v : P.V) :=
  ∃ e f, e ≠ f ∧ P.S.cut.touches e v ∧ P.S.cut.touches f v

structure Catalogue.Junctions where
  node : ∀ c, (C.panel c).V → X
  tag : ∀ c v, (C.panel c).internal v → R.atlas.tag (node c v) = c
  aux : ∀ c v, (C.panel c).internal v → R.aux (node c v)
  clear : ∀ c v, (C.panel c).internal v → ∀ f,
    let S := C.panel c
    (if S.S.cut.side f v then S.front f else S.back f) = false
  site : ∀ c v, (C.panel c).internal v → ∀ f,
    let S := C.panel c
    let D := R.ruler (S.S.name f)
    D.sameSite (node c v) (if S.S.cut.side f v = S.S.reverse f then D.left else D.right)

namespace Catalogue.Junctions

variable {C} (N : C.Junctions)

def onPort (e : E) (x : X) :=
  ∃ c v, (C.panel c).internal v ∧ N.node c v = x ∧
    ∃ f, (C.panel c).S.cut.touches f v ∧ (C.panel c).S.name f = e

variable [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (T : R.Trial) (H : R.LocalTests) (W : Series T.D (levels (Fintype.card X)) R.M)
  (σ : Grid X E R.b) {v : (C.panel c).V}

include H

theorem nominal (hv : (C.panel c).internal v) (f : (C.panel c).F) :
    T.Bscore ((C.panel c).S.name f) (N.node c v) =
      if (C.panel c).S.cut.side f v = (C.panel c).S.reverse f
      then 0 else T.length ((C.panel c).S.name f) := by
  rw [T.score_site H (N.site c v hv f)]
  split
  · exact T.origin _
  · rfl

theorem onPort_nominal {x : X} {e : E} (h : N.onPort e x) :
    R.amp*T.Bscore e x = 0 ∨ R.amp*T.Bscore e x = R.amp*T.length e := by
  obtain ⟨c,v,hv,rfl,f,_,rfl⟩ := h
  rw [N.nominal T H hv]
  split <;> simp

omit H in
private theorem coincide {a d : Bool} {A t b l r : ℝ} (h : (if a then r else l) = 0)
    (hj : b = if a = d then 0 else t) :
    (l + (if d then A*t else 0)) + (if d then -1 else 1)*(A*b) =
      if a then l + A*t + r else 0 := by
  cases a <;> cases d <;> simp_all

theorem initial (hv : (C.panel c).internal v) (f : (C.panel c).F) :
    ((C.panel c).fields T H W).initial (N.node c v) f =
      ((C.panel c).tree T H).tip f v := by
  let S := C.panel c
  let M := S.margins T H
  have hh : (if S.S.cut.side f v then M.right f else M.left f) = 0 := by
    have hc := N.clear c v hv f
    change (if S.S.cut.side f v then S.front f else S.back f) = false at hc
    cases hs : S.S.cut.side f v <;> simp only [hs,Bool.false_eq_true,ite_true,ite_false] at hc ⊢ <;>
      simp [M,Panel.margins,hc]
  exact coincide (A := R.amp) hh (N.nominal T H hv f)

theorem at_node (hv : (C.panel c).internal v) (f : (C.panel c).F) :
    ((C.panel c).tree T H).directed ((C.panel c).values T H W σ (N.node c v)) v f = 0 := by
  let S := C.panel c
  have hz : N.node c v ∈ (S.fields T H W).forbidden f :=
    R.mem_forbidden.mpr (.inl (N.aux c v hv))
  have hh := ((S.fields T H W).forbidden_zero hz σ).trans (N.initial T H W hv f)
  unfold SplitTree.directed Panel.values
  erw [hh]
  unfold SplitTree.tip
  split <;> simp_all

include W in
theorem location (hv : (C.panel c).internal v) (f : (C.panel c).F) :
    ((C.panel c).tree T H).loc ((C.panel c).oriented T H) f v =
      R.amp*T.Bscore ((C.panel c).S.name f) (N.node c v) := by
  let S := C.panel c
  let Z := S.oriented T H
  let u := N.node c v
  have hi := N.initial T H W hv f
  change Z.shift f + Z.direction f * (R.amp*T.Bscore (S.S.name f) u) =
    (S.tree T H).tip f v at hi
  change Z.toBase f ((S.tree T H).tip f v) = _
  rw [← hi,ChannelMap.toBase,add_sub_cancel_left]
  unfold ChannelMap.direction
  split <;> ring

end Catalogue.Junctions
end KiwiLean.R412.Routing.Scheme
