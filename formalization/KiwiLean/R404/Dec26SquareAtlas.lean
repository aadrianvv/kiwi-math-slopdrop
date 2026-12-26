import KiwiLean.R404.Dec26ContourForcesAtlas
import KiwiLean.R404.Dec26SquareSeams
/-! Genuine finite observation programme for an actual contour: each
old room contributes 4N boundary buckets per possible target room, and
its eligible incoming/outgoing banks are separated by a macroscopic
gap d-r. Only a ONE-dimensional r-cover is being paid, irrespective of
contour length or the number of excursions through a small interval. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section
namespace SquareSeams
abbrev Port (ρ:Type*) (N:ℕ):=ρ×ρ×Gate N

theorem port_count (ρ:Type*)[Fintype ρ](N:ℕ):
    Fintype.card (Port ρ N)=Fintype.card ρ^2*(4*N):=by
  simp only [Port,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

variable {ρ:Type*}{N:ℕ}
def vertexCenter (c:ρ→Site)(d r:ℕ)(i:Port ρ N):Site:=center4 (c i.1) d r i.2.2
def bank (c:ρ→Site)(d r:ℕ)(i:Port ρ N):Set Site:={z|
  latticeDist (c i.1) z=2*d ∧ z∈boxAround (c i.2.1) d ∧ z∈boxAround (vertexCenter c d r i) r}
def finiteAtlas (c:ρ→Site)(N d r h:ℕ):Atlas ρ (Port ρ N):=
  {room:=fun j=>Rect.box (c j) (2*d)
   gate:=fun i=>Rect.box (vertexCenter c d r i) (h+1)
   patch:=bank c d r
   source:=Prod.fst
   target:=fun i=>i.2.1}

theorem finite_switches (c:ρ→Site)(Z:Set Site){d r h:ℕ}(dp:0<d)(rp:0<r)(len:4*d<N*r)
    (cover:∀u∈Z,∃j,u∈boxAround (c j) d):(finiteAtlas c N d r h).Switches Z:=by
  intro i u v uz _ old leaves e
  change u∈(Rect.box (c i) (2*d)).sites at old
  change v∉(Rect.box (c i) (2*d)).sites at leaves
  rw [Rect.box_sites] at old leaves
  obtain ⟨j,s,wall,inner,hit,step⟩:=move_covered c Z dp rp len cover uz old leaves e
  refine ⟨(i,j,s),rfl,⟨wall,inner,hit⟩,?_,?_⟩
  · change u∈(Rect.box (c j) (2*d)).sites
    rw [Rect.box_sites]
    exact (show latticeDist _ _≤d from inner).trans (by omega)
  change v∈(Rect.box (c j) (2*d)).sites
  rw [Rect.box_sites]
  exact step

/-- Only legal legs with a nonempty endpoint are observed. All
monochromatic crossing events automatically have nonempty banks. -/
theorem long_leg_both_ends (c:ρ→Site){d r h:ℕ}(gap:r+h+1<d){i j:Port ρ N}
    (chain:i.2.1=j.1)(li:(bank c d r i).Nonempty)(lj:(bank c d r j).Nonempty):
    Disjoint (bank c d r j) (boxAround (vertexCenter c d r i) (h+1)) ∧
    Disjoint (bank c d r i) (boxAround (vertexCenter c d r j) (h+1)):=by
  obtain ⟨a,ma⟩:=li
  obtain ⟨b,mb⟩:=lj
  have into:latticeDist (c j.1) a≤d:=chain ▸ ma.2.1
  have centerin:latticeDist a (vertexCenter c d r i)≤r:=by
    rw [latticeDist_comm];exact ma.2.2
  have out:latticeDist (c j.1) b=2*d:=mb.1
  have centerout:latticeDist (vertexCenter c d r j) b≤r:=mb.2.2
  constructor
  · apply disjoint_left.mpr
    intro z mz nearz
    have d1:=latticeDist_triangle (c j.1) a (vertexCenter c d r i)
    have d2:=latticeDist_triangle (c j.1) (vertexCenter c d r i) z
    have d3:latticeDist (c j.1) z=2*d:=mz.1
    change latticeDist _ _ ≤ h+1 at nearz
    omega
  apply disjoint_left.mpr
  intro z mz nearz
  have hin:latticeDist (c j.1) z≤d:=chain ▸ mz.2.1
  have d1:=latticeDist_triangle (c j.1) z (vertexCenter c d r j)
  have d2:=latticeDist_triangle (c j.1) (vertexCenter c d r j) b
  change latticeDist _ _≤h+1 at nearz
  rw [latticeDist_comm] at nearz
  omega

theorem contour_forces_grid [Fintype ρ][Nonempty ρ]{N d r h:ℕ}(np:0<N)
    (c:ρ→Site)(S Z:Set Site)(sub:Z⊆S)(dp:0<d)(rp:0<r)(len:4*d<N*r)(small:r≤h+1)
    (cover:∀u∈Z,∃j,u∈boxAround (c j) d)(x y a:Site)
    (rx:∀j,x∉(Rect.box (c j) (2*d)).sites)(ry:∀j,y∉(Rect.box (c j) (2*d)).sites)
    (gx:∀i:Port ρ N,x∉(Rect.box (vertexCenter c d r i) (h+1)).sites)
    (gy:∀i:Port ρ N,y∉(Rect.box (vertexCenter c d r i) (h+1)).sites)
    (p:latticeWalkGraph.Walk a a)(openP:∀z∈p.support,z∈Z)(winds:differenceScan p x y≠0):
    (finiteAtlas c N d r h).signedPositive S x y:=by
  let : Nonempty (Fin N):=⟨⟨0,np⟩⟩
  obtain ⟨s,start⟩:=cover a (openP a p.start_mem_support)
  apply (finiteAtlas c N d r h).signed_positive_of_contour S Z sub x y a s _ rx ry gx gy _
    (finite_switches c Z dp rp len cover) p openP winds
  · change a∈(Rect.box (c s) (2*d)).sites
    rw [Rect.box_sites]
    exact (show latticeDist _ _≤d from start).trans (by omega)
  intro j z m
  change z∈(Rect.box (vertexCenter c d r j) (h+1)).sites
  rw [Rect.box_sites]
  exact (show latticeDist _ _≤r from m.2.2).trans small

#print axioms long_leg_both_ends
#print axioms contour_forces_grid
end SquareSeams
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
