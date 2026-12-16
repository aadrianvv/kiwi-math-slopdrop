import KiwiLean.R412.ClusterSpread

/-!
# R412: the intrinsic length metric of parametrized intervals

The primitive length payments are moves within single closed
intervals. Intrinsic distances are infima over finite joins of
those moves. Identification of ends is tested on closed intervals,
so both sides may represent the same original vertex.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Z]

inductive Journey (w : E → ℝ) (f : E → ℝ → Y) : Y → Y → ℝ → Prop
  | stay (x : Y) : Journey w f x x 0
  | step (e : E) (s t : ℝ) (hs : s ∈ Set.Icc 0 (w e)) (ht : t ∈ Set.Icc 0 (w e)) :
    Journey w f (f e s) (f e t) |s-t|
  | join {x y z : Y} {a b : ℝ} :
    Journey w f x y a → Journey w f y z b → Journey w f x z (a+b)

namespace Journey

variable {w : E → ℝ} {f : E → ℝ → Y} {x y : Y} {a : ℝ}

theorem nn (h : Journey w f x y a) : 0 ≤ a := by
  induction h with
  | stay => exact le_rfl
  | step => exact abs_nonneg _
  | join _ _ ih ih' => exact add_nonneg ih ih'

theorem flip (h : Journey w f x y a) : Journey w f y x a := by
  induction h with
  | stay => exact .stay _
  | step e s t hs ht =>
    rw [abs_sub_comm]
    exact .step e _ _ ht hs
  | join _ _ ih ih' =>
    rw [add_comm]
    exact .join ih' ih

theorem maps (h : Journey w f x y a) (g : Y → Z)
    (hg : ∀ e, ∀ s ∈ Set.Icc 0 (w e), ∀ t ∈ Set.Icc 0 (w e),
      dist (g (f e s)) (g (f e t)) ≤ |s-t|) :
    dist (g x) (g y) ≤ a := by
  induction h with
  | stay => rw [dist_self]
  | step e s t hs ht => exact hg e s hs t ht
  | @join x y z _ _ _ _ ih ih' => exact (dist_triangle _ (g y) _).trans (add_le_add ih ih')

end Journey

namespace Diagram

def Tip (H : Diagram V E) (w : E → ℝ) (e : E) (s : ℝ) (u : V) :=
  (s = 0 ∧ H.src e = u) ∨ (s = w e ∧ H.dst e = u)

def Aligned (H : Diagram V E) (w : E → ℝ) (f : E → ℝ → Y) :=
  ∀ e, ∀ s ∈ Set.Icc 0 (w e), ∀ a, ∀ t ∈ Set.Icc 0 (w a), f e s = f a t →
    (e = a ∧ s = t) ∨ ∃ u, H.Tip w e s u ∧ H.Tip w a t u

variable [MetricSpace Y]

structure Intrinsic (H : Diagram V E) (O : Host Y E) (p : V → Y)
    : Prop extends H.Pointed O p where
  positive : ∀ e, 0 < O.length e
  aligned : H.Aligned O.length O.atPos
  approx : ∀ y z : Y, ∀ r > dist y z, ∃ d < r, Journey O.length O.atPos y z d

namespace Intrinsic

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} (A : H.Intrinsic O p)

include A

theorem lip (g : Y → Z)
    (hg : ∀ e, ∀ s ∈ Set.Icc 0 (O.length e), ∀ t ∈ Set.Icc 0 (O.length e),
      dist (g (O.atPos e s)) (g (O.atPos e t)) ≤ |s-t|) : LipschitzWith 1 g := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [NNReal.coe_one,one_mul]
  by_contra! h
  obtain ⟨d,h₁,h₂⟩ := A.approx x y _ h
  exact h₁.not_ge (h₂.maps g hg)

theorem at_tip {e : E} {s : ℝ} {u : V} (h : H.Tip O.length e s u) :
    O.atPos e s = p u := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact A.start e
  exact A.finish e

end Intrinsic
end Diagram
end KiwiLean.R412.Routing
