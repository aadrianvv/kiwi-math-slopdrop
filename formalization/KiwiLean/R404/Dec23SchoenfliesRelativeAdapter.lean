import KiwiLean.R404.Dec24SchoenfliesReturnArc
import Schoenflies.JordanSchoenflies
import Mathlib.Topology.Order.ProjIcc

/-! Optional statement-boundary adapter for Álvaro Begué's Apache-2.0
Schoenflies project, pinned to 05a43d29cde026618777db3d4e4316204ccca237.
Unlike an arbitrary whole arc, every trimmed arc used here has actual
straight access segments at both endpoints. -/
noncomputable section
namespace KiwiLean.R404.GPSArc
open Set Function Topology Real Schoenflies

theorem accessible_chart_from_schoenflies : AccessibleArcCharts Plane:=by
  intro f fi x y ox oy sx sy
  obtain ⟨r⟩:=planeReturn f fi ox oy sx sy
  let T:=schoenfliesCartesianChart (0:Plane)
  let Tmap : C(ℝ × ℝ, Plane) := ⟨T.symm,T.symm.continuous⟩
  let m := Tmap.comp baseline
  let a := Tmap.comp arch
  have mi : Injective m := T.symm.injective.comp (fun _ _ he => Subtype.ext (congrArg Prod.fst he))
  let mr : ReturnArc m :=
    { arc := a
      injective := T.symm.injective.comp modelReturn.injective
      left := congrArg T.symm modelReturn.left
      right := congrArg T.symm modelReturn.right
      separate := fun s t e => modelReturn.separate s t (T.symm.injective e) }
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
  have pz : p z = ⟨doubleArc baseline arch (Sum.inl s),mem_range_self (Sum.inl s)⟩ := Subtype.ext (hp s)
  change T (H (f s))=(s.val,0)
  rw [show H (f s)=(q (p z)).val from EH z,pz,hq (Sum.inl s),cmp,T.apply_symm_apply]
  rfl

theorem physical_interior_charts_from_schoenflies : InteriorArcCharts Plane:=
  interior_charts_of_accessible Plane accessible_chart_from_schoenflies

#print axioms accessible_chart_from_schoenflies
#print axioms physical_interior_charts_from_schoenflies
end KiwiLean.R404.GPSArc
end
