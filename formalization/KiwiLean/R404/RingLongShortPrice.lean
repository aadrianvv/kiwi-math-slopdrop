import KiwiLean.R404.RingLongShortArms
import KiwiLean.R404.RingSpanningComponents
import KiwiLean.R404.RingSignedSparePair
/-! Genuine one-color mixed-BK price for one long plus two short dark
connections and a long bright connection. The spare stays short; the main
mixed factor retains its full macroscopic target. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set MeasureTheory KiwiLean.R404 KiwiLean.R404.Triangular
open scoped Classical
def twoShort (V A T:Set Site)(ω:Config):Prop:=
 ∃ U W:Set Site,∃ i∈A,∃ j∈A,∃ a∈T,∃ b∈T,
    Disjoint U W ∧ U⊆openSites ω∩V ∧ W⊆openSites ω∩V ∧ Walk U i a ∧ Walk W j b
theorem long_and_spare_BK {V A F T:Set Site}(fin:V.Finite):
 let L:=roomPortCross V A F
 (siteLaw critical).real {ω|ω∈L ∧ flipColors ω∈L ∧ twoShort V A T ω}≤
     (siteLaw critical).real (L∩(flipColors ⁻¹' L))*(siteLaw critical).real (roomPortCross V A T):=by
 let L:=roomPortCross V A F
 let K:=roomPortCross V A T
 apply LE.le.trans ?_ (Shore.rim_mixed_BK fin (roomPortCross_reads V A F) (roomPortCross_reads V A T)
      (roomPortCross_increasing V A F) (roomPortCross_increasing V A T))
 apply measureReal_mono _ (measure_ne_top _ _)
 rintro ω ⟨⟨k,kA,v,vF,path⟩,white,U,W,i,iA,j,jA,a,aT,b,bT,dis,us,ws,p,q⟩
 obtain ⟨E,N,en,es,ns,⟨x,xa,lp⟩,sp⟩:=reroute_long_and_short dis us ws iA jA kA p q path
 have forces {Z target:Set Site}{start stop:Site}(zs:Z⊆openSites ω∩V)
     (a0:start∈A)(a1:stop∈target)(walk:Walk Z start stop):
     ColorForces Z ω (roomPortCross V A target):=by
   intro ν same
   refine ⟨start,a0,stop,a1,walk.mono ?_⟩
   intro z hz
   exact ⟨(same hz).trans (zs hz).1,(zs hz).2⟩
 refine ⟨⟨E,N,en,forces es xa vF lp,?_⟩,white⟩
 rcases sp with w|w
 · exact forces ns iA aT w
 exact forces ns jA bT w
#print axioms long_and_spare_BK
end KiwiLean.R398.Arm.Transform.Stop.Peel
