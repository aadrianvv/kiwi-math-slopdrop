import KiwiLean.R398.PeelLogLift
import KiwiLean.R398.PeelCoordinate
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Logarithmic lifting on a closed chart domain

A radial retraction onto the closed disk makes the whole plane
available for the covering map lift. No differentiability or
continuity across the polygonal boundary is required.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real
open scoped Topology
noncomputable section

def retract (z : ℂ) := z / ((max 1 ‖z‖ : ℝ):ℂ)

theorem retract_cont : Continuous retract := by
  refine continuous_id.div (Complex.continuous_ofReal.comp
    (continuous_const.max continuous_norm)) ?_
  exact fun z => Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

theorem retract_mem (z : ℂ) : retract z ∈ closedBall (0:ℂ) 1 := by
  have pos : 0 < max (1:ℝ) ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [mem_closedBall,dist_zero_right,retract,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos pos,div_le_iff₀ pos,one_mul]
  exact le_max_right _ _

theorem retract_eq {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : retract z = z := by
  rw [mem_closedBall,dist_zero_right] at hz
  rw [retract,max_eq_left hz,Complex.ofReal_one,div_one]

def HasLogLift (K : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, ContinuousOn f K → (∀ z ∈ K, f z ≠ 0) →
    ∃ g : ℂ → ℂ, ContinuousOn g K ∧ ∀ z ∈ K, Complex.exp (g z) = f z

theorem DiskMap.closed_lift {V : Set Site} (D : DiskMap V) :
    HasLogLift (closure (tileRegion V)) := by
  intro f cont nz
  have simple : IsSimplyConnected (univ : Set ℂ) := by
    let _ := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty
    change SimplyConnectedSpace (univ : Set ℂ)
    infer_instance
  have c := D.regular.2
  rw [closure_ball _ one_ne_zero] at c
  have maps (z : ℂ) := D.map_closure (retract_mem z)
  have hc : Continuous (f ∘ D.map ∘ retract) :=
    cont.comp_continuous (c.comp_continuous retract_cont retract_mem) maps
  have avoid : 0 ∉ (f ∘ D.map ∘ retract) '' univ := by
    rintro ⟨z,_,eq⟩
    exact nz _ (maps z) eq
  obtain ⟨G,cc,eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp simple isOpen_univ
    hc.continuousOn avoid
  refine ⟨G ∘ D.project,(continuousOn_univ.mp cc).comp_continuousOn D.back.2,?_⟩
  intro z hz
  have e := eq (mem_univ (D.project z))
  simpa only [Function.comp_apply,retract_eq (D.project_closure hz),D.right hz] using e

theorem constant_lift {S : Set ℂ} (conn : IsPreconnected S)
    {f : ℂ → ℂ} (cont : ContinuousOn f S) (one : ∀ z ∈ S, Complex.exp (f z) = 1)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have disc : IsDiscrete (Complex.exp ⁻¹' ({1} : Set ℂ)) :=
    isDiscrete_iff_discreteTopology.mpr
      (Complex.isCoveringMapOn_exp (1:ℂ) (by simp)).discreteTopology_fiber
  have sub : f '' S ⊆ Complex.exp ⁻¹' ({1} : Set ℂ) := by
    rintro _ ⟨z,hz,rfl⟩
    exact one z hz
  have eq := (conn.image f cont).isDiscrete_iff_subsingleton.mp (disc.mono sub)
  exact eq ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
