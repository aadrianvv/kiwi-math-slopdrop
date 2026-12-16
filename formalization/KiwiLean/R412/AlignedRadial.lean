import KiwiLean.R412.LinkLanes
import KiwiLean.R412.JointChoice
import KiwiLean.R412.RadialScore

/-!
# R412: the radial coordinate as an array of the final quotient

Use the actual flattening at both ends of each coarse axis. The
directional arrays are indexed by the levels, with one additional
index for all radial entries. The fixed-coarse-span test implies
the exact 200Δ bound used for the enlargement.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet
open Threshold Bump Bump.Parameters

variable {X I B L E : Type*} {N : ℕ} (S : Sheet X I B L E N)

def radial (e : E) (x : X) :=
  Coarse.radial S.D ((S.ruler e).ρ (S.ruler e).right) ((S.ruler e).ρ x)

@[instance_reducible] def radialMetric (e : E) : PseudoMetricSpace X where
  dist x z := |S.radial e x - S.radial e z|
  dist_self _ := by simp
  dist_comm x z := abs_sub_comm _ _
  dist_triangle _ _ _ := abs_sub_le _ _ _

def Flats := ∀ e x z, (S.ruler e).tied x z → S.radial e x = S.radial e z

theorem Flats.tied {S : Sheet X I B L E N} (h : S.Flats) : S.Tied S.radialMetric := by
  intro e x z hx
  change |S.radial e x-S.radial e z| = 0
  rw [h e x z hx,sub_self,abs_zero]

theorem radial_bound {e : E} {x z : X} {d : ℝ}
    (h : |(S.ruler e).ρ x-(S.ruler e).ρ z| ≤ d*S.D) :
    |S.radial e x-S.radial e z| ≤ d := by
  let R := S.ruler e
  have hh := Coarse.radial_lipschitz (show (1:ℝ) ≤ 1 by rfl)
    (R.ρ R.right/S.D) (R.ρ x/S.D) (R.ρ z/S.D)
  have he : |R.ρ x/S.D - R.ρ z/S.D| ≤ d := by
    rw [← sub_div,abs_div,abs_of_pos R.hd]
    exact (div_le_iff₀ R.hd).mpr h
  simpa only [R,radial,Coarse.radial,div_one] using hh.trans he

namespace Aligned

variable [Fintype L] [DecidableEq L] [Fintype X] {S} {M m : ℕ}
  {aux : X → Prop} {b : ℝ} {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
  (O : S.Aligned J aux b y C)

@[instance_reducible] def vector : Option (Fin (N+1)) → E → PseudoMetricSpace X
  | none => S.radialMetric
  | some j => O.metric j

theorem vector_tied (H : S.Flats) (a : Option (Fin (N+1))) : S.Tied (O.vector a) := by
  cases a with
  | none => exact H.tied
  | some j => exact O.tied j

theorem final_choice (V : StarPlan S.atlas E) (ha : ∀ x z, ∃ p, S.atlas.path x z p)
    [DecidableEq X] (W : History X M) : ∃ D, V.Joint O.vector b (C.delta W N) D :=
  V.joint O.vector (C.delta W N) O.pos ha

end Aligned
end KiwiLean.R412.Adaptive.Sheet
