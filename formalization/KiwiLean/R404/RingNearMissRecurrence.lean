import KiwiLean.R404.RingLongShortPrice
/-! A same-sample comparison for interior versus true bank contacts.
All probabilities here are ordinary critical Bernoulli prices.  The
error retains the *long* mixed-arm factor, at the same far set F.
Hence nearby packet errors can be absorbed at a coarser scale. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set MeasureTheory KiwiLean.R404 KiwiLean.R404.Triangular
open scoped Classical
def mixedReach (V A F:Set Site):Set Config:=
 roomPortCross V A F ∩ (flipColors ⁻¹' roomPortCross V A F)
theorem two_color_bank_comparison {V A B E F T:Set Site}(fin:V.Finite)(enlarge:A⊆E)
   (miss:∀ω:Config,ω∈roomPortCross V A F→ω∉roomPortCross V B F→twoShort V E T (flipColors ω)):
 (siteLaw critical).real (mixedReach V A F) ≤ (siteLaw critical).real (mixedReach V B F) +
    2*((siteLaw critical).real (mixedReach V E F)*(siteLaw critical).real (roomPortCross V E T)):=by
 let μ:=siteLaw critical
 let L:=roomPortCross V E F
 let G:Set Config:={ω|ω∈L ∧ flipColors ω∈L ∧ twoShort V E T ω}
 have keep {ω:Config}(h:ω∈roomPortCross V A F):ω∈L:=by
   obtain ⟨x,xa,y,yf,p⟩:=h
   exact ⟨x,enlarge xa,y,yf,p⟩
 have alloc:mixedReach V A F ⊆ mixedReach V B F ∪ (G ∪ (flipColors ⁻¹' G)):=by
   rintro ω ⟨black,white⟩
   by_cases o:ω∈roomPortCross V B F
   · by_cases s:flipColors ω∈roomPortCross V B F
     · exact Or.inl ⟨o,s⟩
     have spare:=miss (flipColors ω) white s
     rw [Shore.rim_flip_involutive ω] at spare
     exact Or.inr (Or.inl ⟨keep black,keep white,spare⟩)
   · exact Or.inr (Or.inr ⟨keep white,(Shore.rim_flip_involutive ω).symm ▸ keep black,miss ω black o⟩)
 let p:=μ.real (mixedReach V E F)*μ.real (roomPortCross V E T)
 have g:μ.real G≤p:=long_and_spare_BK (A:=E) (F:=F) (T:=T) fin
 have gap:μ.real (G∪(flipColors ⁻¹' G))≤2*p:=(measureReal_union_le (μ:=μ) _ _).trans
   ((add_le_add g ((Shore.rim_flip_le G).trans g)).trans_eq (two_mul p).symm)
 exact (measureReal_mono (μ:=μ) alloc (measure_ne_top _ _)).trans ((measureReal_union_le (μ:=μ) _ _).trans (add_le_add (le_refl _) gap))
#print axioms two_color_bank_comparison
end KiwiLean.R398.Arm.Transform.Stop.Peel
