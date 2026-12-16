import KiwiLean.R412.CatalogueSignals

/-! # R412: the exact arithmetic reader for every assignment name -/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000
open scoped Classical
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Perturbation.Exact Shifts.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [DecidableEq B] {c : B} (P : R.Panel c) (a : P.Pick)
    {T : R.Trial} (H : R.LocalTests) {S : Signals X E} (U : T.Reads S)

namespace Trial.Reads

include U

lemma scaled (f : P.F) : ((P.nameQ a).scaled S f:ℝ) = R.amp*T.length (P.S.name f) := by
  rw [Perturbation.Exact.Name.scaled,Rat.cast_mul,U.amp,U.length]

lemma margin (f : P.F) : ((P.nameQ a).margin S f:ℝ) = T.extra (P.S.name f) := by
  rw [Perturbation.Exact.Name.margin,Rat.cast_sub,U.longer,U.scaled P a]
  rfl

lemma left (f : P.F) : ((P.nameQ a).left S f:ℝ) = (P.margins T H).left f := by
  change ((if P.back f then (P.nameQ a).margin S f else 0 : ℚ):ℝ) =
    if P.back f then T.extra (P.S.name f) else 0
  split
  · exact U.margin P a f
  exact Rat.cast_zero

lemma right (f : P.F) : ((P.nameQ a).right S f:ℝ) = (P.margins T H).right f := by
  change ((if P.front f then (P.nameQ a).margin S f else 0 : ℚ):ℝ) =
    if P.front f then T.extra (P.S.name f) else 0
  split
  · exact U.margin P a f
  exact Rat.cast_zero

theorem cuts : ((P.nameQ a).cuts S).Models (P.tree T H) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro f
  rw [Perturbation.Exact.Name.cuts,Rat.cast_add,Rat.cast_add,U.left P a H,
    U.right P a H,U.scaled P a]
  rfl

lemma shift (f : P.F) : ((P.nameQ a).shift S f:ℝ) = (P.S.channel T R.amp (P.margins T H)).shift f := by
  rw [Perturbation.Exact.Name.shift,Rat.cast_add,U.left P a H]
  change _ + ((if P.S.reverse f then (P.nameQ a).scaled S f else 0 : ℚ):ℝ) =
    _ + (if P.S.reverse f then R.amp*T.length (P.S.name f) else 0)
  split
  · rw [U.scaled P a]
  rw [Rat.cast_zero]

theorem channels : ((P.nameQ a).channels S).Models
    (T.reader (P.S.channel T R.amp (P.margins T H)) R.amp) := by
  have he (f : P.F) : ((P.nameQ a).sign f:ℝ) =
      (P.S.channel T R.amp (P.margins T H)).direction f := by
    change ((if P.S.reverse f then -1 else 1 : ℚ):ℝ) =
      if P.S.reverse f then -1 else 1
    split <;> norm_num
  refine ⟨rfl,?_,?_,he⟩
  · change (fun f => S.forbidden (P.S.name f)) = _
    rw [U.forbidden]
    rfl
  intro x f
  rw [Perturbation.Exact.Name.channels,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,he,U.amp,U.score]
  rw [U.shift P a H]
  rfl

#print axioms cuts
#print axioms channels
end Trial.Reads
end KiwiLean.R412.Routing.Scheme
