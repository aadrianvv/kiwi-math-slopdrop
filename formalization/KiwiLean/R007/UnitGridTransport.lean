import KiwiLean.R007.CoupledReference
import KiwiLean.P4a.WindowGrid
/-! An arbitrary countable unit monitor is implied almost surely by the unit grid at the same constant barrier. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
include law in
theorem unit_grid_transport {ι : Type} [Countable ι] (x : ι → ℝ) (hx : ∀ i, x i∈Icc 0 1) (k : ℝ) :
    ∀ᵐ w ∂P, (∀ q : ℚ, J (interior 1 (grid 1 q)) w ≤ k) → ∀ i, J (interior 1 (x i)) w ≤ k := by
  obtain ⟨_,U,_,cU,_,hU,_⟩ := coupled_continuous_reference law 1
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => hU _ (grid_mem zero_le_one q)),
    ae_all_iff.mpr (fun i => hU _ (hx i))] with w eqg eqx
  intro hw i
  have cuts : ∀ q : ℚ, U (grid 1 q) w - k ≤ 0 := fun q => sub_nonpos.mpr ((eqg q) ▸ hw q)
  have full := (grid_test zero_le_one (Y:=fun y => U y w-k) ((cU w).2.sub continuous_const)).mp cuts
  rw [eqx i]
  exact sub_nonpos.mp (full _ (hx i))
#print axioms unit_grid_transport
end KiwiLean.R007.Gaussian
