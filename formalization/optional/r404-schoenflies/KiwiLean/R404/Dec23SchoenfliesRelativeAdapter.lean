import KiwiLean.R404.Dec23AccessibleInteriorChart
import KiwiLean.R404.TriangularShortcutQuadDecoder
import Schoenflies.JordanSchoenflies
import Schoenflies.JordanClosed
import Schoenflies.AccessibleJoin
import Mathlib.Topology.Order.ProjIcc

/-! Optional statement-boundary adapter for Álvaro Begué's Apache-2.0
  Schoenflies project, pinned to 05a43d29cde026618777db3d4e4316204ccca237.
  Not part of default builds or claimed native receipts before port.
  Unlike an arbitrary whole arc, every trimmed arc used here has actual
  straight access segments at both endpoints. -/
noncomputable section
namespace KiwiLean.R404.GPSArc
open Set Function Topology Real Schoenflies
open KiwiLean.R404.Triangular

private theorem genuineArc (f:C(unitInterval,Plane)) (fi:Injective f):
    IsArcBetween (range f) (f 0) (f 1):=by
  let L:=projIcc (0:ℝ) 1 zero_le_one
  have E (t:unitInterval):L t.val=t:=projIcc_of_mem t.property
  refine ⟨f ∘ L,(f.continuous.comp continuous_projIcc).continuousOn,?_,?_,?_,?_⟩
  · intro t ht u hu eq
    exact congrArg Subtype.val (fi ((congrArg f (E ⟨t,ht⟩)).symm.trans
      (eq.trans (congrArg f (E ⟨u,hu⟩)))))
  · ext z;constructor
    · rintro ⟨x,_,rfl⟩;exact mem_range_self (L x)
    · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,congrArg f (E x)⟩
  · exact congrArg f (E 0)
  · exact congrArg f (E 1)

private theorem planeReturn (f:C(unitInterval,Plane)) (fi:Injective f)
    {l r:Plane} (ol:l∉range f) (orr:r∉range f)
    (sl:openSegment ℝ (f 0) l⊆(range f)ᶜ) (sr:openSegment ℝ (f 1) r⊆(range f)ᶜ):
    Nonempty (ReturnArc f):=by
  have arc:=genuineArc f fi
  have sides:f 0 ≠ f 1:=fi.ne zero_ne_one
  obtain ⟨P,_,ordinary,off⟩:=Schoenflies.exists_simple_arc_of_polyAccessible arc.isArc.isClosed.isOpen_compl
    (Schoenflies.arc_complement arc.isArc).isPreconnected sides
    (Schoenflies.PolyAccessible.of_openSegment ol sl) (Schoenflies.PolyAccessible.of_openSegment orr sr)
  obtain ⟨g,gc,gi,gim,gl,gr⟩:=ordinary
  let q:C(unitInterval,Plane):=⟨fun t=>g t.val,continuousOn_iff_continuous_restrict.mp gc⟩
  have qi:Injective q:=fun s t same=>Subtype.ext (gi s.property t.property same)
  refine ⟨⟨q,qi,gl.symm,gr.symm,?_⟩⟩
  intro t u e
  have mem:q u∈P:=gim ▸ mem_image_of_mem g u.property
  by_cases z:q u=f 0
  · exact Or.inl ⟨fi (e.trans z),qi (z.trans gl.symm)⟩
  by_cases o:q u=f 1
  · exact Or.inr ⟨fi (e.trans o),qi (o.trans gr.symm)⟩
  have inn:q u∈range f:=⟨t,e⟩
  exact False.elim (off ⟨mem,by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro z o⟩ inn)

private theorem genuineLoop {f:C(unitInterval,Plane)} (fi:Injective f) (r:ReturnArc f):
    IsJordanCurve (range (doubleArc f r.arc)):=by
  have sets:range (doubleArc f r.arc)=range f∪range r.arc:=by
    ext x;constructor
    · rintro ⟨t,rfl⟩;cases t with
      | inl t=>exact Or.inl ⟨t,rfl⟩
      | inr t=>exact Or.inr ⟨t,rfl⟩
    · rintro (⟨t,rfl⟩|⟨t,rfl⟩)
      · exact ⟨Sum.inl t,rfl⟩
      · exact ⟨Sum.inr t,rfl⟩
  rw [sets]
  have rev:IsArcBetween (range r.arc) (f 1) (f 0):=by
    rw [r.left,r.right]
    exact (genuineArc r.arc r.injective).reverse
  apply Schoenflies.IsJordanCurve.of_two_arcs (genuineArc f fi) rev
  rintro z ⟨s,rfl⟩ ⟨t,eq⟩
  rcases r.separate _ _ eq.symm with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem accessible_chart_from_schoenflies : AccessibleArcCharts Plane:=by
  intro f fi x y ox oy sx sy
  obtain ⟨r⟩:=planeReturn f fi ox oy sx sy
  let T:=shortcutCartesianChart (0:PhysicalPlane)
  let m:=T.symm.toContinuousMap.comp baseline
  let a:=T.symm.toContinuousMap.comp arch
  have mi:Injective m:=T.symm.injective.comp (fun _ _ he=>Subtype.ext (congrArg Prod.fst he))
  let mr:ReturnArc m:={arc:=a, injective:=T.symm.injective.comp modelReturn.injective,
    left:=congrArg T.symm modelReturn.left,right:=congrArg T.symm modelReturn.right,
    separate:=fun s t e=>modelReturn.separate s t (T.symm.injective e)}
  have cmp (v:unitInterval ⊕ unitInterval):doubleArc m a v=T.symm (doubleArc baseline arch v):=by
    cases v <;>rfl
  obtain ⟨p,hp⟩:=boundary_match f fi r
  obtain ⟨q,hq⟩:=matched_ranges (doubleArc baseline arch) (doubleArc m a)
    (fun s t=>by rw [cmp,cmp,T.symm.injective.eq_iff])
  obtain ⟨H,EH⟩:=Schoenflies.jordan_schoenflies_of_homeomorph (genuineLoop fi r)
    (genuineLoop mi mr) (p.trans q)
  refine ⟨H.trans T,?_⟩
  intro s
  let z:Set.range (doubleArc f r.arc):=⟨f s,mem_range_self (Sum.inl s)⟩
  have pz:p z=⟨baseline s,mem_range_self (Sum.inl s)⟩:=Subtype.ext (hp s)
  change T (H (f s))=(s.val,0)
  rw [show H (f s)=(q (p z)).val from EH z,pz,hq (Sum.inl s),cmp,T.apply_symm_apply]
  rfl

theorem physical_interior_charts_from_schoenflies : InteriorArcCharts Plane:=
  interior_charts_of_accessible Plane accessible_chart_from_schoenflies

#print axioms accessible_chart_from_schoenflies
#print axioms physical_interior_charts_from_schoenflies
end KiwiLean.R404.GPSArc
end
