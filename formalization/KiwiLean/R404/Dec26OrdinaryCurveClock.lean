
import KiwiLean.R404.Dec26OrdinaryOrientedLoops
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Order.Hom.Set

/-! The lifted polygonal traversal is an actual positive reparametrization
of the circle: from its starting phase to phase plus one period is an
order-preserving homeomorphism, not merely a surjection that can pause. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set unitInterval
open scoped unitInterval

theorem clock_is_homeomorphism (h : I → ℝ) (hc : Continuous h) (hm : StrictMono h)
    {p : ℤ} (period : h 1 = h 0 + p) :
    ∃ e : I ≃ₜ Icc (h 0) (h 0 + p), StrictMono e ∧ ∀ t, ↑(e t) = h t := by
  let f (t : I) : Icc (h 0) (h 0 + p) :=
    ⟨h t, hm.monotone (show (0:I) ≤ t from bot_le),period ▸ hm.monotone (show t ≤ (1:I) from le_top)⟩
  have sm : StrictMono f := fun _ _ lt => hm lt
  have onto : Function.Surjective f := by
    intro y
    have yr : y.val ∈ Icc (h 0) (h 1) := ⟨y.property.1, y.property.2.trans_eq period.symm⟩
    obtain ⟨t,ht⟩ := intermediate_value_univ (0:I) (1:I) hc yr
    exact ⟨t,Subtype.ext ht⟩
  let e := StrictMono.orderIsoOfSurjective f sm onto
  exact ⟨e.toHomeomorph,e.strictMono,fun _ => rfl⟩

#print axioms clock_is_homeomorphism
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end

