import KiwiLean.R404.Dec23GPSArcBoundaryMatch

/-! Only an accessible *interior subarc* needs to be put in a chart.
Arcs with wild spiralling endpoints are never asked to have straight
access segments at their ends. This is the deterministic input that
the ordinary (relative) Jordan–Schönflies theorem actually supplies. -/
noncomputable section
namespace KiwiLean.R404.GPSArc
open Set Function Topology Real

def sliceTime (a b t:unitInterval):unitInterval:=
  ⟨(a:ℝ)*(1-(t:ℝ))+(b:ℝ)*(t:ℝ),
    ⟨add_nonneg (mul_nonneg a.2.1 (sub_nonneg.mpr t.2.2)) (mul_nonneg b.2.1 t.2.1),
      (add_le_add (mul_le_mul_of_nonneg_right a.2.2 (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_right b.2.2 t.2.1)).trans_eq (by ring)⟩⟩

def reslice (a b:unitInterval):C(unitInterval,unitInterval):=
  ⟨sliceTime a b,(show Continuous (fun t:unitInterval=>(a:ℝ)*(1-(t:ℝ))+(b:ℝ)*(t:ℝ)) by fun_prop).subtype_mk _⟩

theorem reslice_zero (a b:unitInterval):reslice a b 0=a:=by
  apply Subtype.ext;change (a:ℝ)*(1-0)+(b:ℝ)*0=(a:ℝ);ring

theorem reslice_one (a b:unitInterval):reslice a b 1=b:=by
  apply Subtype.ext;change (a:ℝ)*(1-1)+(b:ℝ)*1=(b:ℝ);ring

theorem reslice_injective {a b:unitInterval}(ab:a<b):Injective (reslice a b):=by
  intro t u e
  apply Subtype.ext
  have E: (a:ℝ)*(1-(t:ℝ))+(b:ℝ)*(t:ℝ)=(a:ℝ)*(1-(u:ℝ))+(b:ℝ)*(u:ℝ):=congrArg Subtype.val e
  have z:((b:ℝ)-(a:ℝ))*((t:ℝ)-(u:ℝ))=0:=by linarith only [E]
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (ne_of_gt (show (a:ℝ)<b from ab))))

theorem range_reslice {a b:unitInterval} (ab:a<b):range (reslice a b)=Icc a b:=by
  ext u;constructor
  · rintro ⟨t,rfl⟩
    have d:0≤(b:ℝ)-(a:ℝ):=sub_nonneg.mpr ab.le
    change (a:ℝ)≤(a:ℝ)*(1-(t:ℝ))+(b:ℝ)*(t:ℝ) ∧ (a:ℝ)*(1-(t:ℝ))+(b:ℝ)*(t:ℝ)≤(b:ℝ)
    constructor
    · nlinarith only [mul_nonneg d t.2.1]
    · nlinarith only [mul_nonneg d (sub_nonneg.mpr t.2.2)]
  · rintro ⟨lo,hi⟩
    have d:0<(b:ℝ)-(a:ℝ):=sub_pos.mpr ab
    let t:unitInterval:=⟨((u:ℝ)-(a:ℝ))/((b:ℝ)-(a:ℝ)),
      ⟨div_nonneg (sub_nonneg.mpr lo) d.le,(div_le_one d).mpr (sub_le_sub_right (show (u:ℝ)≤(b:ℝ) from hi) _)⟩⟩
    refine ⟨t,Subtype.ext ?_⟩
    change (a:ℝ)*(1-(((u:ℝ)-(a:ℝ))/((b:ℝ)-(a:ℝ))))+(b:ℝ)*(((u:ℝ)-(a:ℝ))/((b:ℝ)-(a:ℝ)))=(u:ℝ)
    field_simp [d.ne'];ring

variable (X:Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

def AccessibleArcCharts:Prop:=∀(f:C(unitInterval,X)),Injective f→∀y₀ y₁:X,
  y₀∉range f→y₁∉range f→ openSegment ℝ (f 0) y₀⊆(range f)ᶜ→ openSegment ℝ (f 1) y₁⊆(range f)ᶜ→
  ∃h:X≃ₜℝ×ℝ,∀t:unitInterval,h (f t)=(t.val,0)

def InteriorArcCharts:Prop:=∀(g:C(unitInterval,X)),Injective g→∀U V:Set X,
  IsOpen U→IsOpen V→g 0∈U→g 1∈V→∃a b:unitInterval,a<b ∧ g a∈U ∧ g b∈V ∧
    ∃h:X≃ₜℝ×ℝ,h (g a)=(0,0) ∧ h (g b)=(1,0) ∧ ∀t∈Icc a b,(h (g t)).2=0

theorem interior_charts_of_accessible (H:AccessibleArcCharts X):InteriorArcCharts X:=by
  intro g inj U V oU oV u v
  obtain ⟨a,b,_ap,ab,_b1,ua,vb,out0,out1,seg0,seg1⟩:=accessible_trim g inj oU oV u v
  let f:=g.comp (reslice a b)
  have rg:range f=g '' Icc a b:=by
    change range (g ∘ (reslice a b))=_
    rw [Set.range_comp,range_reslice ab]
  have f0:f 0=g a:=congrArg g (reslice_zero a b)
  have f1:f 1=g b:=congrArg g (reslice_one a b)
  obtain ⟨h,hh⟩:=H f (inj.comp (reslice_injective ab)) (g 0) (g 1)
    (by rwa [rg]) (by rwa [rg]) (by rwa [f0,rg]) (by rwa [f1,rg])
  refine ⟨a,b,ab,ua,vb,h,by rw [←f0];exact hh 0,by rw [←f1];exact hh 1,?_⟩
  intro t ht
  obtain ⟨s,e⟩:t∈range (reslice a b):=by rwa [range_reslice ab]
  exact congrArg Prod.snd ((congrArg (fun z=>h (g z)) e).symm.trans (hh s))

#print axioms reslice_injective
#print axioms interior_charts_of_accessible
end KiwiLean.R404.GPSArc
end
