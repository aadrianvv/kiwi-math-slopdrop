import KiwiLean.R404.DriveReadProjection

/-! The second moment of any weighted sum of revealed signs is
exactly its diagonal query energy. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

def tally (W : Site → Set Config) (F : Finset Site) (a : Site → ℝ) (ω : Config) :=
  ∑ x ∈ F, a x * read W x ω

private theorem expand_sq (W : Site → Set Config) (F : Finset Site) (a : Site → ℝ) (ω : Config) : tally W F a ω ^2 = ∑ i ∈ F, a i * (tally W F a ω * read W i ω) := by
  rw [sq]
  conv_lhs => rhs;unfold tally
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

namespace Search
variable (h : Search A W) (F : Finset Site) (a : Site → ℝ)
include h

theorem integrate {f : Config → ℝ} (m : Bounded f) :
    Integrable (fun ω => tally W F a ω * f ω) crit := by
  simp only [tally,Finset.sum_mul,mul_assoc]
  exact integrable_finsetSum _ fun i _ =>
    (((h.bound i).mul m).integrable.const_mul _)

theorem tally_sum {f : Config → ℝ} (m : Bounded f) :
    (∫ ω, tally W F a ω * f ω ∂crit) =
      ∑ i ∈ F, a i * ∫ ω, read W i ω * f ω ∂crit := by
  simp only [tally,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (((h.bound i).mul m).integrable.const_mul _))]
  simp only [integral_const_mul]

theorem square_integrable : Integrable (fun ω => (tally W F a ω)^2) crit := by
  simp only [expand_sq W F a]
  exact integrable_finsetSum _ fun i _ => (h.integrate F a (h.bound i)).const_mul _

theorem energy :
    (∫ ω, tally W F a ω ^2 ∂crit) = ∑ i ∈ F, a i ^2 * (crit).real (W i) := by
  simp only [expand_sq W F a]
  rw [integral_finsetSum _ (fun i _ => (h.integrate F a (h.bound i)).const_mul _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_const_mul,h.tally_sum F a (h.bound i),Finset.sum_eq_single_of_mem i hi,
    h.diagonal,sq,mul_assoc]
  intro j _ e
  rw [h.off e,mul_zero]

#print axioms energy

end Search

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
