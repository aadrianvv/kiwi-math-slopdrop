import KiwiLean.R412.ClusterLabels
import KiwiLean.R412.AugmentedInverse

/-!
# R412: auxiliary points in one cluster are close

Original vertices and stub tips use the owners selected before
folding, so the short-component spread estimate applies directly.
A new cut vertex is alone in its colour. Adding the two unit
leaves still fits the working distance parameter.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram.Posts

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}
  {S : Finset E} {J : ℝ} {R : H.Readout O p F D}
  {h i : ℕ} {T : Host Z E} {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}
  {M : ∀ l : Long S, R.Marks l.val J}
  {W : Owners M B}
  {L : H.Fold O.length S h T (fun x => z (.inl x))}
  {hj : 10*((h:ℝ)+1)*D ≤ J}

open Spread

namespace Owners

variable [Fintype E] (W : Owners M B) (U : H.Prepared O F D h i S T z B)

include U in
theorem cluster (hh : 2 ≤ h) (hd : 1 ≤ D) (he : Fintype.card E ≤ h)
    (u v : H.Pegs O.length S) (ht : (H.shades S).peg u = (H.shades S).peg v) :
    gd W.source (.inr u) (.inr v) ≤ unit h (radix h ^ i * D) := by
  let a := radix h ^ i * D
  have ha : D ≤ a :=
    le_mul_of_one_le_left R.positive.le (one_le_pow₀ (radix_one h))
  have hl := unit_min hh (R.positive.le.trans ha)
  have hc : 0 ≤ (h:ℝ)*a := mul_nonneg (by positivity) (R.positive.le.trans ha)
  have hu : 3*(h:ℝ)*a + 2 ≤ unit h a := by linarith
  rcases u with u|u <;> rcases v with v|v
  · have hs := (H.paint_iff S _ _).mp (Sum.inl.inj ht)
    have hh' := R.target.toPointed.component R.connected
      ((card_le_univ S).trans he) hh R.positive.le ha R.inverse U.short hs (W.visit u) (W.visit v)
    exact (Hair.via G (Hair.owners W.wire) R.connected (.inr (.inl u)) (.inr (.inl v))).trans
      ((add_le_add hh' le_rfl).trans hu)
  · cases ht
  · cases ht
  obtain rfl := Sum.inr.inj ht
  rw [gd_self]
  exact le_trans (by linarith) hu

end Owners

end Diagram.Posts
end KiwiLean.R412.Routing
