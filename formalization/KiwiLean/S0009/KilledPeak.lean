import KiwiLean.S0009.SpatialBlock
import KiwiLean.S0009.SpatialCover

/-! The maximum under geometric killing has tail O(x exp(-x))
in drift units, uniformly in the mesh. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
def Peak (V : Tilt) (x : ℝ) : Set Word := {w | ∃ z, x ≤ V.height w z}
def HalfPeak (V : Tilt) (x : ℝ) (neg : Bool) : Set Word :=
  {w | ∃ z ∈ half neg, x ≤ V.height w z}

theorem Reaches.half_peak {V : Tilt} {μ : Measure Word} [IsFiniteMeasure μ] {b : ℤ → ℝ}
    (R : V.Reaches μ b) (bn : ∀ z, 0 ≤ b z) {neg : Bool}
    (decay : ∀ z ∈ half neg, b z ≤ V.corr z) {x : ℝ} (p : 2 ≤ x) :
    μ.real (V.HalfPeak x neg) ≤ 8*blockConstant*x*exp (-x) := by
  obtain ⟨N,t,q,r⟩ := V.shell_scale
  have B := blockConstant_pos
  have xp : 0 < x := by linarith
  rw [show 8*blockConstant*x*exp (-x) = 2*(4*blockConstant*x*exp (-x)) by ring]
  apply geometric_cover (fun k => V.Crest x (shell neg k N) N) (by positivity)
  · intro k
    have H (z : ℤ) (hz : z ∈ segment (shell neg k N) N) : b z ≤ (1/2)^k := by
      obtain ⟨u,v⟩ := shell_segment neg k N hz
      exact (decay z u).trans (V.shell_corr r v)
    apply (R.block bn p (by positivity) H).trans
    have E : 1+N*V.speed*x ≤ 4*x := by nlinarith
    linarith [mul_le_mul_of_nonneg_right E
      (show 0 ≤ blockConstant*(1/2)^k*exp (-x) by positivity)]
  rintro w ⟨z,hz,g⟩
  obtain ⟨k,hk⟩ := shell_cover t hz
  exact ⟨k,z,hk,g⟩

theorem killed_peak (V : Tilt) {x : ℝ} (p : 2 ≤ x) :
    V.experiment.real (V.Peak x) ≤ 16*blockConstant*x*exp (-x) := by
  have H (neg : Bool) := V.reach_killed.half_peak
    (fun z => (V.corr_pos z).le) (neg := neg) (fun _ _ => le_rfl) p
  have E : V.Peak x ⊆ V.HalfPeak x true ∪ V.HalfPeak x false := by
    rintro w ⟨z,hz⟩
    exact (le_total z 0).imp (fun u => ⟨z,u,hz⟩) (fun u => ⟨z,u,hz⟩)
  apply (measureReal_mono E).trans
  apply (measureReal_union_le _ _).trans
  linarith [H true,H false]

end Tilt
end KiwiLean.S0009
