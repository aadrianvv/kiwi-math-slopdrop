import KiwiLean.R412.TileTerrain

/-!
# R412: the witnessed scales for all finite halos

The search radius is twenty times the forest ball radius.
It absorbs the 13-radius exterior test as well as the smaller
joint-support tests. All these estimates fit inside the forced
seam collars, with no numerical input from a lifted metric.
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

def haloRadius (h : ℕ) (a : ℝ) := 2000 * locality h * unit h a

theorem radius_bounds (hh : 2 ≤ h) (hd : 1 ≤ D) (i : ℕ) :
    let a := radix h ^ i * D
    let d := unit h a
    let r := haloRadius h a
    let J := marker h a
    1 ≤ d ∧ 100*D ≤ d ∧ 10010*d ≤ r ∧ 3*(r+1)+200*D ≤ 500*J ∧ d+1 ≤ 500*J := by
  let a := radix h ^ i * D
  have hm : D ≤ a := le_mul_of_one_le_left (zero_le_one.trans hd) (one_le_pow₀ (radix_one h))
  have hl : 10^9 ≤ locality h := by
    unfold locality
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith [show 0 ≤ 1000*((h:ℝ)+1)^4 by positivity]))
  have h₀ : 0 ≤ a := zero_le_one.trans (hd.trans hm)
  have hn : 100 * D ≤ unit h a := by
    have hu : 2 ≤ (h:ℝ) := by exact_mod_cast hh
    unfold unit
    exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 100)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) h₀)
  have hv : 1 ≤ unit h a := by linarith
  have hp := mul_le_mul_of_nonneg_right hl (zero_le_one.trans hv)
  change 1 ≤ unit h a ∧ 100*D ≤ unit h a ∧ 10010*unit h a ≤ haloRadius h a ∧
    3*(haloRadius h a+1)+200*D ≤ 500*marker h a ∧ unit h a+1 ≤ 500*marker h a
  unfold haloRadius marker
  exact ⟨hv,hn,by linarith,by linarith,by linarith⟩

namespace Placed

variable [Fintype E] [Nonempty E]
  {M₀ : ∀ l : Long S, R.Marks l.val (marker h (radix h ^ i * D))}
  {W₀ : Owners M₀ B} {hj₀ : 10*((h:ℝ)+1)*D ≤ marker h (radix h ^ i * D)}
  (P : Placed W₀ L hj₀) (U : H.Prepared O F D h i S T z B)
  (hc : H.Whole) (hh : 2 ≤ h) (hd : 1 ≤ D)

def physical {tag : X ⊕ H.Pegs O.length S → Tripling.Cluster (H.Bases S) (Long S)}
    (ht : ((H.shades S).tests M₀).Passes W₀.source D tag)
    (hp : ∀ a, tag (.inr a) = (H.shades S).peg a)
    (ha : ∀ x, (∀ s, 10*D < gd W₀.source (((H.shades S).tests M₀).mark s) x) →
      tag x = (H.shades S).table M₀ x)
    (hb : ∀ s x, ((H.shades S).tests M₀).collar W₀.source D s x →
        tag x = ((H.shades S).tests M₀).sides s (((H.shades S).tests M₀).sign W₀.source s x)) :
    (graph H O.length S).Terrain (Incisions.intact S)
      (Tripling.Cluster (H.Bases S) (Long S)) P.target W₀.embedding
      (unit h (radix h ^ i * D)) (haloRadius h (radix h ^ i * D)) := by
  have hu := radius_bounds hh hd i
  dsimp only at hu
  exact P.terrain hc hu.2.1 hu.2.2.2.2 (W₀.five U hh hd) hu.1
    (by linarith [hu.1,hu.2.2.1]) hu.2.2.2.1 ht hp ha hb

end Placed
end Diagram.Posts
end KiwiLean.R412.Routing
