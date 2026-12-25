import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
/-! # A common erosion and mesh bound, before the marks and the domain -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Filter Real
open scoped Topology
def portRadius (g : ℝ) := min (g/16) (1/100)
theorem portRadius_pos {g : ℝ} (gpos : 0<g) : 0<portRadius g :=
  lt_min (div_pos gpos (by norm_num)) (by norm_num)

theorem port_tolerances {g cut C γ : ℝ} (gp : 0<g) (cp : 0<cut) (gam : 0<γ) :
    ∃ h M : ℝ, 0<h ∧ ∀ m≥M, let e := C*m^(-γ)
      e+h ≤ cut ∧ portRadius g ≤ g/8-e ∧ ∀s:ℝ, 10*s≤1/4 → portRadius g≤1-(10*s+2*e) := by
  let E := min (cut/2) (min (g/16) (1/100))
  have ep : 0<E := lt_min (half_pos cp) (portRadius_pos gp)
  have f : Tendsto (fun m : ℝ => C*m^(-γ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop gam).const_mul C
  obtain ⟨M,price⟩ := eventually_atTop.mp (f.eventually (gt_mem_nhds ep))
  refine ⟨cut/2,M,half_pos cp,?_⟩
  intro m hm
  have cmp : C*m^(-γ) < E := price m hm
  have c := cmp.trans_le (min_le_left (cut/2) (min (g/16) (1/100)))
  have g' := cmp.trans_le ((min_le_right (cut/2) _).trans (min_le_left (g/16) (1/100)))
  have n := cmp.trans_le ((min_le_right (cut/2) _).trans (min_le_right (g/16) (1/100)))
  have rg : portRadius g ≤ g/16 := min_le_left .. 
  have rn : portRadius g ≤ 1/100 := min_le_right ..
  exact ⟨by linarith only [c],by linarith only [rg,g'],fun s hs => by linarith only [rn,hs,n]⟩
#print axioms port_tolerances
end KiwiLean.R404.RingTransfer
