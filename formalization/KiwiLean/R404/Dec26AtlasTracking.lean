import KiwiLean.R404.Dec26AtlasRoads

/-! Hysteretic winding reconstruction. A path changes rooms only just
before it leaves the old one; the new room contains that edge. Even when
an actual open contour crosses the seam the same way arbitrarily many
times, all displacements can be tracked with ONE bounded initial offset.
There are no unidentified microscopic endpoints across rooms. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.Atlas
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section
variable {ρ ι:Type*}(A:Atlas ρ ι)

def History (S:Set Site)(x y a:Site)(r:ρ)(V:ι→ℤ)(M:ℤ)(z:Site)(s:ℤ):Prop:=
  (z∈(A.room r).sites ∧ s=twoPhase (A.room r) x y z-twoPhase (A.room r) x y a) ∨
  ∃i u K,u∈A.patch i ∧ Walk (S∩(A.room (A.target i)).sites) u z ∧ -M-4≤K ∧ K≤M+4 ∧
    s=K+V i-offset (A.room (A.target i)) (A.gate i) x y+twoPhase (A.room (A.target i)) x y z

/-- Only boundary transitions in the single (possibly much smaller)
connected witness Z must be covered; discarded corner patches need not
contain *no* open sites on the original sheet S. -/
def Switches (Z:Set Site):Prop:=
  ∀r u v,u∈Z→v∈Z→u∈(A.room r).sites→v∉(A.room r).sites→adjacent u v→
    ∃i,A.source i=r ∧ u∈A.patch i ∧ u∈(A.room (A.target i)).sites ∧ v∈(A.room (A.target i)).sites

theorem track_path (S Z:Set Site)(subset:Z⊆S)(x y a:Site)(r:ρ)(home:a∈(A.room r).sites)
    (rx:∀s,x∉(A.room s).sites)(ry:∀s,y∉(A.room s).sites)
    (gx:∀i,x∉(A.gate i).sites)(gy:∀i,y∉(A.gate i).sites)(inc:∀i,A.patch i⊆(A.gate i).sites)
    (sw:A.Switches Z)(V:ι→ℤ)(M:ℤ)(bound:∀i,-M≤V i∧V i≤M)
    (lev:∀i j,A.source j=A.target i→
      across (S∩(A.room (A.target i)).sites) (A.patch i) (A.patch j) →
      V j - V i = offset (A.room (A.target i)) (A.gate j) x y-offset (A.room (A.target i)) (A.gate i) x y)
    {z:Site}{s:ℤ}(path:Orbit Z x y a z s):
    A.History S x y a r V M z s:=by
  induction path with
  | start h => exact Or.inl ⟨home,by omega⟩
  | @step u v t old e visible ih =>
    have uZ:=orbit_in old
    have hop (c:ρ)(um:u∈(A.room c).sites)(vm:v∈(A.room c).sites):=
      edge_phase e (A.room c) x y (rx c) (ry c) um vm
    have short (c:ρ)(um:u∈(A.room c).sites)(vm:v∈(A.room c).sites):
        Walk (S∩(A.room c).sites) u v:=
      (Walk.refl (show u∈S∩(A.room c).sites from ⟨subset uZ,um⟩)).tail e ⟨subset visible,vm⟩
    rcases ih with ⟨ur,oldVal⟩|⟨j,entry,K,bnk,run,lo,hi,oldVal⟩
    · by_cases vr:v∈(A.room r).sites
      · exact Or.inl ⟨vr,by have jump:=hop r ur vr; omega⟩
      obtain ⟨i,_,contact,um,vm⟩:=sw r u v uZ visible ur vr e
      let C:=t-V i-twoPhase (A.gate i) x y u
      have off:=offset_at (A.room (A.target i)) (A.gate i) x y (rx _) (ry _) (gx i) (gy i)
        (show u∈(A.room (A.target i)).sites∩(A.gate i).sites from ⟨um,inc i contact⟩)
      have jump:=hop (A.target i) um vm
      have av:=phase_bounds (A.room r) x y a
      have uv:=phase_bounds (A.room r) x y u
      have gv:=phase_bounds (A.gate i) x y u
      have val:=bound i
      refine Or.inr ⟨i,u,C,contact,short _ um vm,?_,?_,?_⟩ <;> dsimp only [C] <;>omega
    have ur:=run.target_mem.2
    by_cases keep:v∈(A.room (A.target j)).sites
    · refine Or.inr ⟨j,entry,K,bnk,run.tail e ⟨subset visible,keep⟩,lo,hi,?_⟩
      have jump:=hop _ ur keep
      omega
    obtain ⟨i,frm,contact,um,vm⟩:=sw (A.target j) u v uZ visible ur keep e
    have measured:=lev j i frm ⟨entry,bnk,u,contact,run⟩
    have before:=offset_at (A.room (A.target j)) (A.gate i) x y (rx _) (ry _) (gx i) (gy i)
      (show u∈(A.room (A.target j)).sites∩(A.gate i).sites from ⟨ur,inc i contact⟩)
    have after:=offset_at (A.room (A.target i)) (A.gate i) x y (rx _) (ry _) (gx i) (gy i)
      (show u∈(A.room (A.target i)).sites∩(A.gate i).sites from ⟨um,inc i contact⟩)
    have jump:=hop _ um vm
    exact Or.inr ⟨i,u,K,contact,short _ um vm,lo,hi,by omega⟩

theorem history_bound {S:Set Site}{x y a z:Site}{r:ρ}{V:ι→ℤ}{M s:ℤ}(nonneg:0≤M)
    (bounded:∀i,-M≤V i∧V i≤M)(hist:A.History S x y a r V M z s):
    |s|≤2*M+7:=by
  rw [abs_le]
  rcases hist with ⟨_,eq⟩|⟨i,u,K,_,_,lo,hi,eq⟩
  · have one:=phase_bounds (A.room r) x y z
    have two:=phase_bounds (A.room r) x y a
    omega
  have one:=offset_bounds (A.room (A.target i)) (A.gate i) x y
  have two:=phase_bounds (A.room (A.target i)) x y z
  have three:=bounded i
  omega

#print axioms track_path
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.Atlas
