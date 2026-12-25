import KiwiLean.R404.RingCycleTwoCapArms
import KiwiLean.R404.RingNearFarWallSeparator
/-! An actual path missing a designated bank, with uncolored near and far routes
to exposed sites, supplies two disjoint original dark arms on a buffered cap.
No conformal charts or critical probability results enter the argument. -/
noncomputable section
namespace KiwiLean.R398.Arm
open Set KiwiLean.R404.Triangular
theorem two_dark_arms_between_wall_connectors {V B:Set Site} (dom:Domain V) (ℓ:Site→ℝ) {h e s q r:ℝ}
    {ω:Config} {x t:Site} (lip:∀i∈V,∀j∈V,adjacent i j→|ℓ j-ℓ i|≤2*e)
    (ep:0≤e) (sq:q≤s) (off:q<r) (spare:h+3*e≤q)
    (xt:Walk ((openSites ω∩V)∩{z|ℓ z≤s}) x t)
    (bank:∀a∈V∩{z|ℓ z≤s},∀v∉V,adjacent a v→a∈B)
    (miss:∀a∈B,¬Walk (openSites ω∩V) x a)
    (near:∃p y,Walk {i|i∈V ∧ ℓ i≤h+e} x p ∧ adjacent p y ∧ y∉V)
    (far:∃p y,Walk {i|i∈V ∧ r≤ℓ i} t p ∧ adjacent p y ∧ y∉V):
    ∃ (U W:Set Site) (z z' u v:Site), Disjoint U W ∧ U⊆{i|ω i=false}∩V ∧ W⊆{i|ω i=false}∩V ∧
      ℓ z≤h+3*e ∧ ℓ z'≤h+3*e ∧ q-2*e≤ℓ u ∧ q-2*e≤ℓ v ∧ Walk U z u ∧ Walk W z' v:=by
  let P (k:ℝ):Set Site:={z|ℓ z≤k}
  obtain ⟨C,_,cv,black,⟨z,zc,zv,zn⟩,⟨w,wc,_,wr⟩⟩:=missed_wall_hits_near_and_far dom xt bank miss near far
  have short:ℓ z≤h+3*e:=by linarith only [zn,ep]
  have next (i:Site) (vi:i∈C.vertices) (zi:adjacent i z):ℓ i≤h+3*e:=by
    have pay:ℓ i-ℓ z≤2*e:=(abs_le.mp (lip z zv i (cv vi) (adjacent_symm zi))).2
    linarith only [pay,zn]
  have dark (i:Site) (vi:i∈C.vertices) (iq:i∈P q):ω i=false:=black _ vi (iq.trans sq)
  have nw:w∉P q:=fun hh=>off.not_ge (wr.trans hh)
  obtain ⟨U,W,j,u,v,dis,uc,vc,jz,ud,vd,pu,pv⟩:=closed_cycle_cap_arms C cv zc wc
    (show z∈P q from short.trans spare) nw (show P q⊆P q from Subset.rfl)
    (fun i vi iz=>(next i vi iz).trans spare) dark
  have judge {j:Site} (vj:j∈V) (hj:j∈wallLedge V (P q)):q-2*e≤ℓ j:=by
    obtain ⟨_,i,vi,out,ji⟩:=hj
    have high:q<ℓ i:=lt_of_not_ge out
    have gap:ℓ i-ℓ j≤2*e:=(abs_le.mp (lip j vj i vi ji)).2
    linarith only [high,gap]
  have jn:ℓ j≤h+3*e:=by
    have pay:ℓ j-ℓ z≤2*e:=(abs_le.mp (lip z zv j (vc pv.1).2 (adjacent_symm jz))).2
    linarith only [pay,zn]
  exact ⟨U,W,z,j,u,v,dis,uc,vc,short,jn,judge (uc (Walk.target_mem pu)).2 ud,
    judge (vc (Walk.target_mem pv)).2 vd,pu,pv⟩
#print axioms two_dark_arms_between_wall_connectors
end KiwiLean.R398.Arm

