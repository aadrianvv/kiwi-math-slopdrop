import KiwiLean.R404.RingLinearWallData
import KiwiLean.R404.RingLocalWallTwoArms
/-! Missing a literal bank forces two disjoint opposite-color arms, from
the small cap out to a fixed fraction of the parent cap (not its square). -/
noncomputable section
namespace KiwiLean.R398.Arm
open Set KiwiLean.R404.Triangular
theorem short_arms_of_linear_miss {V B:Set Site} (dom:Domain V) {ℓ:Site→ℝ}{h s e q:ℝ}
    (G:LinearWallData V B ℓ h s e)(ep:0≤e)(spare:h+3*e≤q)(room:q<s-3*e)
    {ω:Config} {x y:Site}(close:ℓ x≤h)(far:s<ℓ y)(bright:Walk (openSites ω∩V) x y)
    (miss:∀a∈B,¬Walk (openSites ω∩V) x a):
    ∃(U W:Set Site)(i j a b:Site),Disjoint U W ∧ U⊆{z|ω z=false}∩V ∧ W⊆{z|ω z=false}∩V ∧
      ℓ i≤h+3*e ∧ ℓ j≤h+3*e ∧ q-2*e≤ℓ a ∧ q-2*e≤ℓ b ∧ Walk U i a ∧ Walk W j b:=by
  have inside:ℓ x≤s:=by linarith only [close,spare,room,ep]
  rcases bright.stay_or_first_exit (D:={z|ℓ z≤s}) inside with stay|⟨t,z,w,edge,zcol,zoff⟩
  · exact (far.not_ge (Walk.target_mem stay).2).elim
  have high:s<ℓ z:=lt_of_not_ge zoff
  have vt:t∈V:=(Walk.target_mem w).1.2
  have pay:ℓ z-ℓ t≤2*e:=(abs_le.mp (G.step t vt z zcol.2 edge)).2
  have ex:s-3*e≤ℓ t-e:=by linarith only [high,pay]
  exact two_dark_arms_between_wall_connectors dom ℓ G.step ep (by linarith only [room,ep]) room spare w
    G.wall miss (G.closePort x bright.1.2 close) (G.farWeaken vt ex)
#print axioms short_arms_of_linear_miss
end KiwiLean.R398.Arm
