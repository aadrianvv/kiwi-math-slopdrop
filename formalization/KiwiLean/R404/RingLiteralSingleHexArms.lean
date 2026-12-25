import KiwiLean.R404.Dec23SingleHexDiskClock
import KiwiLean.R404.Dec24PhysicalDiskCircles
/-! # Exact DGLZ finite event, for every outer domain and every coloring
The closed-hexagon graph representation and the disjoint-region representation
agree *before* any limiting, monotonicity or comparison argument. Both exclude
the central site, and the outer rim is met from inside the annulus. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PhysicalArm
open Set Function MeasureTheory
private theorem native_simple_of_region {V:Set Site} {x y:Site} (w:Walk V x y):
    ∃p:latticeWalkGraph.Walk x y,p.IsPath ∧ ∀q∈p.support,q∈V:=by
  obtain ⟨p,hp⟩:=LatticeWalkGraph.walk_with_support w
  exact ⟨p.bypass,p.bypass_isPath,fun z hz=>hp z (p.support_bypass_subset_support hz)⟩
private theorem region_of_native_path {u v:Site} (p:latticeWalkGraph.Walk u v):
    Walk {x:Site|x∈p.support} u v:=by
  induction p with
  | nil=>exact Walk.refl (by simp)
  | @cons u w _ e p ih=>
    have h:adjacent u w:=e
    exact (Walk.refl (show u∈{x:Site|x∈(SimpleGraph.Walk.cons e p).support} by simp)).tail h
      (show w∈{x:Site|x∈(SimpleGraph.Walk.cons e p).support} by simp)
      |>.trans (ih.mono (by intro i hi; exact List.mem_cons_of_mem u hi))
theorem annularArms_eq_literal_faces (D:Set Site):Clock.annularArms D=alternatingFaces D:=by
  ext ω
  constructor
  · rintro ⟨A,sub⟩
    choose t rim path using A.reaches
    choose p simpPath contained using fun i=>native_simple_of_region (path i)
    refine ⟨⟨A.direction,A.ordered,A.first,t,?_,p,simpPath,?_,?_⟩⟩
    · intro i
      obtain ⟨w,iw,ext⟩:=(rim i).2
      exact ⟨w,ext,iw⟩
    · intro i j ne
      exact Set.disjoint_left.mpr fun k hi hj=>Set.disjoint_left.mp (A.disjoint ne) (contained i k hi) (contained j k hj)
    · intro i q h
      exact ⟨sub i (contained i q h),A.colored i q (contained i q h)⟩
  · rintro ⟨A⟩
    let V (i:Fin 4):Set Site:={q|q∈(A.path i).support}
    have sub(i:Fin 4):V i⊆D:=fun z h=>(A.colored i z h).1
    refine ⟨⟨A.direction,A.ordered,A.first,V,A.disjoint,fun i z h=>(A.colored i z h).2,?_⟩,sub⟩
    intro i
    obtain ⟨v,out,edge⟩:=A.contact i
    exact ⟨A.endSite i,⟨sub i (A.path i).end_mem_support,v,edge,out⟩,region_of_native_path (A.path i)⟩
#print axioms annularArms_eq_literal_faces
end KiwiLean.R404.Triangular.PhysicalArm


