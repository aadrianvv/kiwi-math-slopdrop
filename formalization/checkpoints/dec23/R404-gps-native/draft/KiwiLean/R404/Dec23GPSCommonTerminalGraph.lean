import KiwiLean.R404.Dec23GPSOwnerGraph

/-! The area-moment test asks whether **one** component meets k different
cells, not whether separate pairs might be linked by different components.
Two separated guard gates make every reported component macroscopic. -/
noncomputable section
open Real Set Relation
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Overlap

def common {I:Type*} (U:Set Site) (A:I→Set Site):Prop:=
  ∃x∈U,∀i,∃y∈A i,Walk U x y

theorem common_component_graph {J I:Type*} (U:Set Site) (A:I→Set Site) (P:J→Set Site) (pick:Site→J)
    (h:ℕ) (pos:0<h) (cover:∀x∈U,U∩boxAround x (h+1)⊆P (pick x))
    (i j:I) (gap:∀a∈A i,∀b∈A j,4*h≤latticeDist a b):
    common U A ↔ ∃p:J×Set Site,parent U P h p ∧ ∀k,∃q:J×Set Site,parent U P h q ∧
       (A k∩q.2).Nonempty ∧ ReflTransGen (link U P h) p q:=by
  constructor
  · rintro ⟨x,_,H⟩
    obtain ⟨a,ma,xa⟩:=H i
    obtain ⟨b,mb,xb⟩:=H j
    have AB:=xa.symm.trans xb
    have big:=gap a ma b mb
    let atS:=fun z=>named U P (pick z,z)
    have path:ReflTransGen (link U P h) (atS a) (atS b):=names_connected pos cover AB (by omega)
    refine ⟨atS a,endpoint_spans pos cover AB (by omega),?_⟩;intro k
    obtain ⟨z,hz,XZ⟩:=H k
    have AZ:=xa.symm.trans XZ;have BZ:=xb.symm.trans XZ
    have far:2*h≤latticeDist a z ∨ 2*h≤latticeDist b z:=by
      have sep:=latticeDist_triangle a z b;rw [latticeDist_comm z b] at sep;omega
    refine ⟨atS z,?_,⟨z,hz,named_mem cover XZ.target_mem⟩,?_⟩
    · rcases far with f|f
      · apply endpoint_spans pos cover AZ.symm;rw [latticeDist_comm];omega
      · apply endpoint_spans pos cover BZ.symm;rw [latticeDist_comm];omega
    · rcases far with f|f
      · exact names_connected pos cover AZ f
      · exact path.trans (names_connected pos cover BZ f)
  · rintro ⟨p,hp,H⟩
    have pr:=hp
    obtain ⟨x,hx,eq,_⟩:=hp
    have xp:x∈p.2:=by rw [eq];exact Walk.refl hx
    refine ⟨x,hx.1,?_⟩;intro k
    obtain ⟨q,_,⟨z,hz,zq⟩,route⟩:=H k
    refine ⟨z,hz,?_⟩
    have go {r:J×Set Site} (W:ReflTransGen (link U P h) p r):∀v∈r.2,Walk U x v:=by
      induction W with
      | refl=>exact fun _ hv=>parent_walk pr xp hv
      | tail _ E ih=>
        obtain ⟨_,hr,s,hs,sub,_⟩:=E
        have pair:=sub (Walk.refl hs);exact fun _ hv=>(ih _ pair.1).trans (parent_walk hr pair.2 hv)
    exact go route z zq

#print axioms common_component_graph
end KiwiLean.R404.Triangular.GPSNetwork.Overlap
