import KiwiLean.R412.Potential
import KiwiLean.R412.StarDiscipline
import KiwiLean.R412.SheetSearch

/-!
# R412: the order-free transport conditions in a geometric guess

Use the local potential bound rather than requiring the stored
chart order to be a host walk. Retain the same static observations,
single-edge geometry and unit-window bound.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet
open Threshold

variable {X I B L E Y : Type*} {N : ℕ} {S : Sheet X I B L E N} [MetricSpace Y]

structure Transport (S : Sheet X I B L E N) (F : Interpolation S.graph Y) (T : Host Y E) where
  axis : E → ProjectionAxis X S.D
  sites : ∀ e, (axis e).Sites (S.steps e)
  agrees : ∀ e, S.ruler e =
    (sites e).ruler (S.ruler e).paired (S.ruler e).tied (S.ruler e).norm_ge
  paired : ∀ e x y, (S.ruler e).paired.Adj x y → |(axis e).t x - (axis e).t y| ≤ 1
  zeros : ∀ e x y, (S.ruler e).tied x y → (axis e).t x = (axis e).t y
  projects : ∀ e, F.Projects S.labels (S.support e) (axis e).t (T.atPos e)
  localFlows : ∀ x y o, S.atlas.path x y (localRoute o) →
    (S.parts x y (localRoute o)).Carries T axis (F.send x) (F.send y)

variable {F : Interpolation S.graph Y} {T : Host Y E}

def Lift.transport (U : S.Lift F T) : S.Transport F T :=
  ⟨U.axis,U.sites,U.agrees,U.paired,U.zeros,U.projects,
    fun x y o h => (U.localPaths x y o h).carries⟩

namespace Transport

variable (U : S.Transport F T)

def directional (j : Fin (N+1)) (e : E) (x y : X) :=
  scaled (S.scale j) |(U.axis e).t x-(U.axis e).t y|

def scalar (j : Fin (N+1)) (e : E) (i : Fin (S.steps e+1)) (x : X) :=
  signed (S.scale j) ((U.axis e).t ((U.sites e).atSite i)) ((U.axis e).t x)

def array : S.Columns → ℝ
  | .inl _ => 0
  | .inr (j,⟨e,i⟩) =>
    Ruler.values (S.labels.onSupport (S.support e)) (U.directional j e) (U.scalar j e) i

variable [Fintype X] [Fintype E] {b : ℝ} (H : S.Data F b)

include H

theorem legal (j : Fin (N+1)) (e : E) :
    (S.ruler e).Legal (S.labels.onSupport (S.support e)) (U.directional j e)
      (U.scalar j e) (S.scale j) S.K := by
  rw [U.agrees e]
  have hl : (S.K:ℝ)/(100*b) ≤ S.K := div_le_self H.hk.le (by linarith [H.hb])
  exact (U.sites e).legal (zero_lt_one.trans_le (H.scales j (Nat.le_of_lt_succ j.isLt)))
    _ (U.projects e) H.window hl H.connected (U.paired e) (U.zeros e)

theorem links (j : Fin (N+1)) :
    Coupled S.atlas S.parts (F.sigma (S.scale j)) (U.directional j) :=
  fun x y o h => (U.localFlows x y o h).dominate
    (zero_lt_one.trans_le (H.scales j (Nat.le_of_lt_succ j.isLt)))

theorem bounded (p : S.Columns) : |U.array p| ≤ 2 := by
  rcases p with _|⟨j,e,i⟩
  · simp [array]
  · exact (U.legal H j e).bounded i

end Transport
end KiwiLean.R412.Adaptive.Sheet
