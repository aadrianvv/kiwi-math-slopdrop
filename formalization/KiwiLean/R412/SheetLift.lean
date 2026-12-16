import KiwiLean.R412.Sheet

/-!
# R412: the geometric inputs for one simultaneous matrix

The hidden coordinates are used only to exhibit a real feasible
point. They need agree with the observable ruler, cover the
projected intervals on label edges, respect paired jumps and
forced zeros, and trace the local links. No long chart premise is
required.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet
open Threshold

variable {X I B L E Y : Type*} {N m : ℕ} {S : Sheet X I B L E N} [MetricSpace Y]

structure Lift (S : Sheet X I B L E N) (F : Interpolation S.graph Y) (T : Host Y E) where
  axis : E → ProjectionAxis X S.D
  sites : ∀ e, (axis e).Sites (S.steps e)
  agrees : ∀ e, S.ruler e =
    (sites e).ruler (S.ruler e).paired (S.ruler e).tied (S.ruler e).norm_ge
  paired : ∀ e x y, (S.ruler e).paired.Adj x y → |(axis e).t x - (axis e).t y| ≤ 1
  zeros : ∀ e x y, (S.ruler e).tied x y → (axis e).t x = (axis e).t y
  projects : ∀ e, F.Projects S.labels (S.support e) (axis e).t (T.atPos e)
  localPaths : ∀ x y o, S.atlas.path x y (localRoute o) →
    (S.parts x y (localRoute o)).Traces T axis (F.send x) (F.send y)

structure Data [Fintype X] [Fintype E] (S : Sheet X I B L E N)
    (F : Interpolation S.graph Y) (b : ℝ) : Prop where
  count : (Fintype.card E:ℝ) ≤ b
  hb : 1 ≤ b
  hk : 0 < (S.K:ℝ)
  window : F.window S.labels (S.K/(100*b))
  scales : ∀ j ≤ N, 1 ≤ (S.scale j:ℝ)
  decreasing : Antitone (fun j => (S.scale j:ℝ))
  anchor : ∀ i ∈ S.labels.labels, S.z i ∈ S.labels.points i
  connected : ∀ i ∈ S.labels.labels, Interpolation.Joined S.graph (S.labels.points i)
  large : (Fintype.card X:ℝ)^2 ≤ (S.scale 0:ℝ)

namespace Lift

variable {F : Interpolation S.graph Y} {T : Host Y E} (U : S.Lift F T)

def directional (j : Fin (N+1)) (e : E) (x y : X) :=
  scaled (S.scale j) |(U.axis e).t x-(U.axis e).t y|

def scalar (j : Fin (N+1)) (e : E) (i : Fin (S.steps e+1)) (x : X) :=
  signed (S.scale j) ((U.axis e).t ((U.sites e).atSite i)) ((U.axis e).t x)

def values (j : Fin (N+1)) (e : E) :=
  Ruler.values (S.labels.onSupport (S.support e)) (U.directional j e) (U.scalar j e)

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
  coupled_of_traces (zero_lt_one.trans_le (H.scales j (Nat.le_of_lt_succ j.isLt)))
    U.localPaths

end Lift
end KiwiLean.R412.Adaptive.Sheet
