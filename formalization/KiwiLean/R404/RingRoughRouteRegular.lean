import KiwiLean.R404.RingRoughRouteSurface

/-! Regularity is selected once, before the sequence, coupling,
centres, and all the other path tests. It follows from strict nesting
of the upper surface even in the absence of convergence information
at individual arm radii. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock Corridor Seam.Arms
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

def Regular (u i : ℝ) : Prop :=
  ContinuousAt (fun z : ℝ × ℝ => surface z.1 z.2) (u,i)

theorem regular_surface (prices : RoadPrices) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ u ∉ B, ∃ E : Set ℝ, E.Countable ∧
      ∀ i ∉ E, 0 < i → 4*i < u → Regular u i := by
  let F := fun _ : Unit => fun u i => surface u (i/2)
  have nest : ∀ a u i v j, 0 < i → 2*j < v → v < u → i < j → F a u i ≤ F a v j := by
    intro a u i v j pos wide vu ij
    exact surface_nested prices (half_pos pos) (by linarith : i/2 < j/2) (by linarith) vu
  obtain ⟨B,ct,good⟩ := regular_strict_annuli F (fun _ _ _ _ _ => surface_bounds ..) nest
  refine ⟨B,ct,?_⟩
  intro u ub
  obtain ⟨E,ec,test⟩ := good u ub
  refine ⟨(fun x : ℝ => x/2) '' E,ec.image _,?_⟩
  intro i out ip wide
  have re := test (2*i) (fun h => out ⟨_,h,by ring⟩) (by positivity) (by linarith) ()
  have arg : ContinuousAt (fun z : ℝ × ℝ => (z.1,2*z.2)) (u,i) := by fun_prop
  have comp := re.comp (f:=fun z : ℝ × ℝ => (z.1,2*z.2)) arg
  unfold Regular
  simpa only [Function.comp_def,F,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using comp

attribute [local irreducible] surface

theorem Regular.squeeze {u i : ℝ} (reg : Regular u i) (ip : 0 < i) (wide : 4*i < u)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < i ∧ 4*(i+d) < u-d ∧
      surface (u-d) (i+d) - surface (u+d) (i-d) < ε := by
  unfold Regular at reg
  have one : Tendsto (fun z : ℝ => surface (u-z) (i+z)) (𝓝 0) (𝓝 (surface u i)) := by
    have arg : Tendsto (fun z : ℝ => (u-z,i+z)) (𝓝 0) (𝓝 (u,i)) := by
      simpa using (by fun_prop : ContinuousAt (fun z : ℝ => (u-z,i+z)) 0).tendsto
    exact reg.tendsto.comp arg
  have two : Tendsto (fun z : ℝ => surface (u+z) (i-z)) (𝓝 0) (𝓝 (surface u i)) := by
    have arg : Tendsto (fun z : ℝ => (u+z,i-z)) (𝓝 0) (𝓝 (u,i)) := by
      simpa using (by fun_prop : ContinuousAt (fun z : ℝ => (u+z,i-z)) 0).tendsto
    exact reg.tendsto.comp arg
  have ok : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ d < i ∧ 4*(i+d) < u-d ∧
      surface (u-d) (i+d) - surface (u+d) (i-d) < ε := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds ip).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (show 0 < (u-4*i)/5 by linarith)).filter_mono nhdsWithin_le_nhds,
      ((one.sub two).eventually_lt_const (show surface u i - surface u i < ε by linarith)).filter_mono
        nhdsWithin_le_nhds] with d dp di fine small
    exact ⟨dp,di,by linarith only [fine],small⟩
  exact ok.exists

#print axioms regular_surface
#print axioms Regular.squeeze
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
