import KiwiLean.R412.CatalogueCeiling

/-!
# R412: the nominal lengths, extra margins and channel maps of the same trial

Pass from the rational solver report to the data used by the
simultaneous assignment theorem without choosing any new LP point.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000
open Finset
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Bump.Exact Perturbation Perturbation.Exact Shifts.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] [DecidableEq X]

structure Trial.Reads (T : R.Trial) (S : Signals X E) : Prop where
  score : ∀ e x, (S.score e x:ℝ) = T.Bscore e x
  length : ∀ e, (S.length e:ℝ) = T.length e
  forbidden : S.forbidden = R.forbidden
  amp : (S.amp:ℝ) = R.amp
  longer : (S.longer:ℝ) = T.longer

abbrev Output (R : Scheme X J I B L E) := Report X E R.M R.sheet.size

structure Trial.Explains (T : R.Trial) (s : R.Output) : Prop where
  point : T.y = s.y
  tower : T.W.tower = s.tower
  named : T.W.tower.SelfNamed
  metric : Scores s.d T.D
  reads : T.Reads s.S

namespace Catalogue
variable [DecidableEq B] [DecidableEq E] (C : R.Catalogue)
    {raw : E → X → ℚ} {u : X → Bool} (hr : ∀ e x, (raw e x:ℝ) = (R.ruler e).ρ x)
    (hu : ∀ x, u x = true ↔ R.aux x)
    (T : R.Trial) (H : R.LocalTests)

include H hr hu in
theorem reads : T.Reads
    (signals R.tables R.M (levels (Fintype.card X)) R.D (ampScale R.Δ R.M) raw
      (C.menu raw u).forbidden T.y) := by
  let f := R.tables.score R.M R.D (ampScale R.Δ R.M) raw T.y
  have hf (e x) : (f e x:ℝ) = T.Bscore e x := by
    have hh := H.tables_match.score_eq T.O (D := R.D) (raw := raw)
      (by rw [Rat.cast_natCast]; rfl) hr (ampScale R.Δ R.M) e x
    rw [ampScale_eq] at hh
    exact hh
  let len := fun e => f e (R.tables.right e)
  have hl (e) : (len e:ℝ) = T.length e := by
    exact (hf _ _).trans (congrArg (T.Bscore e) (H.tables_match.right_eq e))
  have hp : ((if h : (univ : Finset E).Nonempty then univ.sup' h len else 0 : ℚ):ℝ) =
      Bump.peak univ T.length := by
    rw [Bump.peak]
    split
    · exact sup_cast _ hl
    exact Rat.cast_zero
  have ha : (1000*R.tables.b^2*(((levels (Fintype.card X)+4:ℕ):ℚ)*R.M):ℚ) =
      1000*(R.b:ℚ)^2*(((levels (Fintype.card X)+4:ℕ):ℚ)*R.M) := rfl
  refine ⟨hf,hl,C.forbidden_eq hr hu,?_,?_⟩
  · simp only [signals,ha,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat]
    rfl
  simp only [signals,ha,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_natCast,
    Rat.cast_ofNat,Rat.cast_one]
  rw [hp,H.tables_match.b_eq]
  rfl

#print axioms reads
end Catalogue
end KiwiLean.R412.Routing.Scheme
