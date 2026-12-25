import KiwiLean.R404.RingNearMissRecurrence
import KiwiLean.R404.RingUncoloredMissToShort
/-! Genuine finite-mesh three-arm charge for an arbitrary (possibly jagged)
linear wall. The two scale-dependent events use the *same* Bernoulli colors;
we keep the macroscopic mixed-arm factor instead of losing it to a union bound. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set MeasureTheory KiwiLean.R404 KiwiLean.R404.Triangular
theorem linear_wall_mixed_price {V B F:Set Site} (dom:Domain V){ℓ:Site→ℝ}{h s e q:ℝ}
    (G:LinearWallData V B ℓ h s e)(ep:0≤e)(spare:h+3*e≤q)(room:q<s-3*e)
    (away:∀y∈F,s<ℓ y):
    (siteLaw critical).real (mixedReach V {x|ℓ x≤h} F) ≤ (siteLaw critical).real (mixedReach V B F) +
     2*((siteLaw critical).real (mixedReach V {x|ℓ x≤h+3*e} F) *
        (siteLaw critical).real (roomPortCross V {x|ℓ x≤h+3*e} {y|q-2*e≤ℓ y})):=by
  apply two_color_bank_comparison dom.1
  · intro x hx
    change ℓ x≤h at hx
    change ℓ x≤h+3*e
    linarith only [hx,ep]
  rintro ω ⟨x,hx,y,yf,arm⟩ fail
  have missed:∀a∈B,¬Walk (openSites ω∩V) x a:=by
    intro a ab xa
    exact fail ⟨a,ab,y,yf,xa.symm.trans arm⟩
  obtain ⟨U,W,i,j,a,b,du,uc,wc,ni,nj,fa,fb,pi,pj⟩:=
    short_arms_of_linear_miss dom G ep spare room hx (away y yf) arm missed
  have dark:{z|ω z=false}∩V⊆openSites (flipColors ω)∩V:=by
    rintro z ⟨col,vz⟩
    refine ⟨?_,vz⟩
    change (!(ω z))=true
    rw [show ω z=false from col]
    decide
  exact ⟨U,W,i,ni,j,nj,a,fa,b,fb,du,uc.trans dark,wc.trans dark,pi,pj⟩
#print axioms linear_wall_mixed_price
end KiwiLean.R398.Arm.Transform.Stop.Peel
