import KiwiLean.R404.Dec25CorridorRectangleFaces
import KiwiLean.R404.TriangularReservoirArmMoments
import KiwiLean.R404.Dec25CorridorCauchyPanel

/-! No boundary measurability assumptions on a subset of the countable
lattice are needed. Both colours and arbitrary banks are measured in
the original i.i.d. experiment, not under independent copies. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory KiwiLean.R404.GPSRoom
open scoped Classical

def colourCross (D P Q:Set Site)(b:Bool):Set Config:={u|across (D∩{z|u z=b}) P Q}

theorem measurable_colourCross (D P Q:Set Site)(b:Bool):MeasurableSet (colourCross D P Q b):=by
  let I: Set (Site×Site):={p|p.1∈P ∧ p.2∈Q}
  have eq:colourCross D P Q b=⋃p:I,{u:Config|Walk (D∩{z|u z=b}) p.val.1 p.val.2}:=by
    ext u;simp only [colourCross,across,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨x,hx,y,hy,w⟩=>⟨⟨(x,y),hx,hy⟩,w⟩,fun ⟨p,h⟩=>⟨p.val.1,p.property.1,p.val.2,p.property.2,h⟩⟩
  rw [eq];apply MeasurableSet.iUnion;intro p;apply measurableSet_walk;intro x
  by_cases ma:x∈D
  · have eq: {u : Config|x∈D∩{z|u z=b}}={u|u x=b}:=by ext z;simp [ma]
    rw [eq];exact (measurableSet_singleton b).preimage (measurable_pi_apply x)
  · have eq: {u : Config|x∈D∩{z|u z=b}}=∅:=by ext z;simp [ma]
    rw [eq];exact MeasurableSet.empty

theorem Rect.finite_sites (D:Rect):D.sites.Finite:=by
  apply ((Set.finite_Icc D.xlo D.xhi).prod (Set.finite_Icc D.ylo D.yhi)).subset
  rintro z ⟨a,b,c,d⟩;exact ⟨⟨a,b⟩,⟨c,d⟩⟩

theorem colourCross_mono {D A B P Q:Set Site}(pa:P⊆A)(qb:Q⊆B)(c:Bool):
    colourCross D P Q c⊆colourCross D A B c:=by
  rintro u ⟨x,hx,y,hy,w⟩;exact ⟨x,pa hx,y,qb hy,w⟩

theorem coupled_middle_cross {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    {p:Set.Icc (0:ℝ) 1}{F:Ω→Config}(mp:MeasurePreserving F μ (siteLaw p))(D P Q U V X Y:Set Site)(c:Bool)
    (pu:P⊆U)(qv:Q⊆V)(ux:U⊆X)(vy:V⊆Y):
    μ.real (errors (F ⁻¹' colourCross D P Q c) (F ⁻¹' colourCross D U V c)) ≤
      (siteLaw p).real {u|∃b:Bool,¬(across (D∩{z|u z=b}) X Y ↔ across (D∩{z|u z=b}) P Q)}:=by
  let T:=errors (colourCross D P Q c) (colourCross D U V c)
  have tm:MeasurableSet T:=((measurable_colourCross ..).diff (measurable_colourCross ..)).union
    ((measurable_colourCross ..).diff (measurable_colourCross ..))
  change μ.real (F ⁻¹' T) ≤ _
  rw [mp.measureReal_preimage tm.nullMeasurableSet]
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro u (⟨h,no⟩|⟨h,no⟩)
  · exact (no (colourCross_mono pu qv c h)).elim
  exact ⟨c,fun e=>no (e.mp (colourCross_mono ux vy c h))⟩

#print axioms measurable_colourCross
#print axioms coupled_middle_cross
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

