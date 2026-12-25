import KiwiLean.R404.RingRimClusterCount
import KiwiLean.R404.RingSpanningGeometry
/-! # Charging the actual two-color packet observations to distinct spanning components
Only components really linking the common observation sets are counted. The
upper bound is independent of the number of ordered boundary packets. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Classical
def rimPort {V:Set Site} (D:Pointed V) (I:Set ℝ) : Set Site:=
  {x|∃a∈I,∃y,Exposed V x y ∧ D.edge a=middle x y}
theorem owned_contact {V:Set Site} {D:Pointed V} {I:Set ℝ} {S E F:Set Site} (fin:V.Finite)
    (inside:rimPort D I⊆E) (hit:∃x∈rimPort D I,∃y∈F,Walk (S∩V) x y) :
    ∃X∈spanningPieces V E F S fin,∃a∈I,rimContact D X a:=by
  obtain ⟨x,hit,y,yf,p⟩:=hit
  have self:Walk (S∩V) x x:=Walk.refl p.1
  refine ⟨rimPiece (S∩V) x,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨x,fin.mem_toFinset.mpr p.1.2,rfl⟩,⟨x,self,inside hit⟩,y,p,yf⟩,?_⟩
  obtain ⟨a,ai,v,ex,eq⟩:=hit
  exact ⟨a,ai,x,self,v,ex,eq⟩
theorem true_two_color_packet_count {ι:Type*} [LinearOrder ι] {V:Set Site} (D:Pointed V) (fin:V.Finite)
    (E F S T:Set Site) (dis:Disjoint S T)
    (I:ι→Set ℝ) (fit:∀i,I i⊆Icc 0 (2*π)) (sorted:∀i j,i<j→∀a∈I i,∀b∈I j,a≤b)
    (inside:∀i,rimPort D (I i)⊆E) (J:Finset ι)
    (left:∀i∈J,∃x∈rimPort D (I i),∃y∈F,Walk (S∩V) x y)
    (right:∀i∈J,∃x∈rimPort D (I i),∃y∈F,Walk (T∩V) x y):
    J.card≤2*(spanningPieces V E F S fin).card*(spanningPieces V E F T fin).card:=by
  apply cluster_packet_count D _ _ ?_ ?_ ?_ I fit sorted J
  · intro j jj
    obtain ⟨A,a,az⟩:=owned_contact fin (inside j) (left j jj)
    obtain ⟨B,b,bz⟩:=owned_contact fin (inside j) (right j jj)
    exact ⟨A,a,B,b,az,bz⟩
  · intro A a
    have q:=spanningPieces_spec a
    exact ⟨q.2.1.trans inter_subset_right,q.2.2.1⟩
  · intro B b
    have q:=spanningPieces_spec b
    exact ⟨q.2.1.trans inter_subset_right,q.2.2.1⟩
  intro A a B b
  exact dis.mono ((spanningPieces_spec a).2.1.trans inter_subset_left) ((spanningPieces_spec b).2.1.trans inter_subset_left)
#print axioms true_two_color_packet_count
end KiwiLean.R398.Arm.Transform.Stop.Peel
