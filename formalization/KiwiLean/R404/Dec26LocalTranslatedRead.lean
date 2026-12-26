import KiwiLean.R404.Dec25CorridorMeasurableCross
import KiwiLean.R404.TriangularArmTranslation

/-! Exact microscopic translation of an ordinary one-colour read. It
preserves the *marginal* local bracket price for every translated patch,
including a different shift in every room/mesh. No assertion identifies
a joint law after moving its separate queries by different vectors. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead
open scoped Topology

def sitesTranslated (a:Site)(V:Set Site):Set Site:=(fun x=>a+x) '' V

theorem translated_walk {a i j:Site}{V:Set Site}:
    Walk (sitesTranslated a V) (a+i) (a+j) ↔ Walk V i j:=by
  constructor
  · intro w
    have H:=w.add_left (-a) (V:=V) (by rintro x ⟨u,vu,rfl⟩;simpa only [neg_add_cancel_left] using vu)
    simpa only [neg_add_cancel_left] using H
  exact fun w=>w.add_left a (fun u vu=>⟨u,vu,rfl⟩)

theorem translated_read (a:Site)(V P Q:Set Site)(b:Bool):
    colourCross (sitesTranslated a V) (sitesTranslated a P) (sitesTranslated a Q) b =
      shiftConfig a ⁻¹' colourCross V P Q b:=by
  ext f
  have cfg:sitesTranslated a (V∩{z|shiftConfig a f z=b})=sitesTranslated a V∩{z|f z=b}:=by
    ext z
    constructor
    · rintro ⟨u,⟨uv,col⟩,rfl⟩;exact ⟨⟨u,uv,rfl⟩,col⟩
    rintro ⟨⟨u,uv,rfl⟩,col⟩;exact ⟨u,⟨uv,col⟩,rfl⟩
  change across _ _ _ ↔ across _ _ _
  rw [←cfg]
  constructor
  · rintro ⟨_,⟨u,pu,rfl⟩,_,⟨v,qv,rfl⟩,w⟩
    exact ⟨u,pu,v,qv,translated_walk.mp w⟩
  rintro ⟨u,pu,v,qv,w⟩
  exact ⟨a+u,⟨u,pu,rfl⟩,a+v,⟨v,qv,rfl⟩,translated_walk.mpr w⟩

theorem translated_local_bracket_price {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    {p:Set.Icc (0:ℝ) 1}(F:Ω→Config)(mp:MeasurePreserving F μ (siteLaw p))
    (a:Site)(V P Q:Set Site)(b:Bool):
    μ.real (F ⁻¹' colourCross (sitesTranslated a V) (sitesTranslated a P) (sitesTranslated a Q) b)=
      μ.real (F ⁻¹' colourCross V P Q b):=by
  rw [translated_read]
  have H:=((measurePreserving_shiftConfig p a).comp mp).measureReal_preimage
    (measurable_colourCross V P Q b).nullMeasurableSet
  exact H.trans (mp.measureReal_preimage (measurable_colourCross V P Q b).nullMeasurableSet).symm

#print axioms translated_read
#print axioms translated_local_bracket_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
