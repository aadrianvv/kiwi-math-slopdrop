import KiwiLean.R404.Dec26PhysicalShiftClash
/-! An actual path observation may be an arbitrarily rough domain chosen
*after* the colours are seen, not a preselected rectangle. If its room
and both ports are squeezed between two fixed tested triples, a single
pointwise error set controls ALL such observations. We never multiply
an individual error by the huge number of admissible fillings. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory GPSPlane.Cutoff.Moment.Seam
open KiwiLean.R398.Arm (critical)
open scoped Classical
noncomputable section

def arbitrarySiteRead (W A B:Set Site)(b:Bool)(ω:Config):Prop:=
 across (W∩{z|ω z=b}) A B

theorem arbitrarySiteRead_mono {W A B W' A' B':Set Site}(floor:W⊆W')(start:A⊆A')(finish:B⊆B')
    {b:Bool}{ω:Config}(hit:arbitrarySiteRead W A B b ω):arbitrarySiteRead W' A' B' b ω:=by
  obtain ⟨x,hx,y,hy,w⟩:=hit
  exact ⟨x,start hx,y,finish hy,w.mono (show (W ∩ {z | ω z=b}) ⊆ (W' ∩ {z | ω z=b}) from inter_subset_inter floor Subset.rfl)⟩

def entireAdaptiveMismatch (D P Q L A B H C T:Rect)(b:Bool):Set Config:=
 {ω|∃W U V:Set Site,L.sites⊆W ∧ W⊆H.sites ∧ A.sites⊆U ∧ U⊆C.sites ∧
                   B.sites⊆V ∧ V⊆T.sites ∧
      ¬(SingleMove.linkRead D P Q b ω↔arbitrarySiteRead W U V b ω)}

theorem all_domain_fills_at_once (D P Q L A B H C T:Rect)(b:Bool):
    entireAdaptiveMismatch D P Q L A B H C T b⊆clash D P Q L A B b∪clash D P Q H C T b:=by
  rintro ω ⟨W,U,V,win,wout,uin,uout,vin,vout,no⟩
  by_contra outside
  apply no
  have lower:(SingleMove.linkRead D P Q b ω↔SingleMove.linkRead L A B b ω):=
    not_not.mp (fun h=>outside (Or.inl h))
  have upper:(SingleMove.linkRead D P Q b ω↔SingleMove.linkRead H C T b ω):=
    not_not.mp (fun h=>outside (Or.inr h))
  exact ⟨fun h=>arbitrarySiteRead_mono win uin vin (lower.mp h),
         fun h=>upper.mpr (arbitrarySiteRead_mono wout uout vout h)⟩

theorem all_domain_fills_price (μ:Measure Config)[IsFiniteMeasure μ](D P Q L A B H C T:Rect)(b:Bool):
    μ.real (entireAdaptiveMismatch D P Q L A B H C T b)≤
      μ.real (clash D P Q L A B b)+μ.real (clash D P Q H C T b):=
  (measureReal_mono (all_domain_fills_at_once ..)).trans (measureReal_union_le ..)

#print axioms all_domain_fills_at_once
#print axioms all_domain_fills_price
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

