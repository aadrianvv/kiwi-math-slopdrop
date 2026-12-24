import KiwiLean.R404.Dec24SchoenfliesArcCore
import Schoenflies.JordanClosed
import Schoenflies.AccessibleJoin
import Mathlib.Topology.Order.ProjIcc

/-! Optional statement-boundary adapter for Álvaro Begué's Apache-2.0
Schoenflies project, pinned to 05a43d29cde026618777db3d4e4316204ccca237.
Unlike an arbitrary whole arc, every trimmed arc used here has actual
straight access segments at both endpoints. -/
noncomputable section
namespace KiwiLean.R404.GPSArc
open Set Function Topology Real Schoenflies

theorem planeReturn (f:C(unitInterval,Plane)) (fi:Injective f)
    {l r:Plane} (ol:l∉range f) (orr:r∉range f)
    (sl:openSegment ℝ (f 0) l⊆(range f)ᶜ) (sr:openSegment ℝ (f 1) r⊆(range f)ᶜ):
    Nonempty (ReturnArc f):=by
  have arc:=genuineArc f fi
  have sides:f 0 ≠ f 1:=fi.ne zero_ne_one
  obtain ⟨P,_,ordinary,off⟩:=Schoenflies.exists_simple_arc_of_polyAccessible arc.isArc.isClosed.isOpen_compl
    (Schoenflies.arc_complement arc.isArc).isPreconnected sides
    (Schoenflies.PolyAccessible.of_openSegment ol sl) (Schoenflies.PolyAccessible.of_openSegment orr sr)
  obtain ⟨g,gc,gi,gim,gl,gr⟩:=ordinary
  let q:C(unitInterval,Plane):=⟨fun t=>g t.val,continuousOn_iff_continuous_domRestrict.mp gc⟩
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


#print axioms planeReturn
end KiwiLean.R404.GPSArc
end
