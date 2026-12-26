import KiwiLean.R404.Dec26TrueTransverseSwitch
import KiwiLean.R404.Dec26SignedWireExact
import KiwiLean.R404.Dec26WindingCornerStability
/-! Genuine finite coloured event to an explicit all-positive chart
programme: there is no assumption of a continuum contour, a bound on
its length, or a separately sampled terminal piece. The only required
good event in this direction is one original 1-arm exclusion at the
eight transverse wall intersections per macroscopic chart. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def wallAtlas {ρ:Type*}(D:Rect)(cent:ρ→Site)(N d r h:ℕ):Atlas ρ (Port ρ N):=
  (finiteAtlas cent N d r h).restrictPatch (fun i=>keepSide D (vertexCenter cent d r i) (h+2))

def panelCorners {ρ:Type*}(D:Rect)(cent:ρ→Site)(d:ℕ)(v:ρ×CornerIndex):Site:=crossPoint D (cent v.1) d v.2

theorem filtered_contour_complete {ρ:Type*}[Fintype ρ] [Nonempty ρ]
    (D P Q:Rect)(cent:ρ→Site)(ω:Config)(x y:Site)(k d r h N b:ℕ)
    (np:0<N)(dp:0<d)(rp:0<r)(count:4*d<N*r)(small:r≤h+1)(sc:r+(h+2)+b≤d)
    (wide:4*(d:ℤ)<D.xhi-D.xlo)(tall:4*(d:ℤ)<D.yhi-D.ylo)
    (lines:∀j,Transverse D (cent j) d (h+2))
    (deepX:(Rect.box x (4*d)).sites ⊆core D P (k+4*d))
    (deepY:(Rect.box y (4*d)).sites ⊆core D Q (k+4*d))
    (cover:∀u∈(D.grow 1).sites,4*d<latticeDist u x→4*d<latticeDist u y→∃j,u∈boxAround (cent j) d)
    (rx:∀s,x∉(Rect.box (cent s) (2*d)).sites)(ry:∀s,y∉(Rect.box (cent s) (2*d)).sites)
    (gx:∀i:Port ρ N,x∉(Rect.box (vertexCenter cent d r i) (h+1)).sites)
    (gy:∀i:Port ρ N,y∉(Rect.box (vertexCenter cent d r i) (h+1)).sites)
    (good:CornerClear (openSites ω) (fun v=>boxAround (panelCorners D cent d v) (r+(h+2)))
      (fun v=>boxAround (panelCorners D cent d v) b)):
    (¬wireRead D P Q (k+4*d) false ω) → (wallAtlas D cent N d r h).ordinaryVote D P Q k ω x y:=by
  intro failed
  let C:=(D.grow 1).sites \ D.sites
  let W:=onboardWhite D P Q (k+4*d) ω
  let cut:=fun z:Site=>∀v:ρ×CornerIndex,z∉boxAround (panelCorners D cent d v) (r+(h+2))
  let Z:=C∪{z∈W|cut z}
  let T:=fullWhite D P Q (k+4*d) ω
  have centerMem (u:Site):(u∈(Rect.box u (4*d)).sites):=by
    rw [Rect.box_sites];change latticeDist u u≤4*d;rw [latticeDist_self];omega
  have hx:=deepX (centerMem x)
  have hy:=deepY (centerMem y)
  have support:C∪W⊆T:=by
    rintro u (o|w)
    · exact Or.inl o.2
    exact Or.inr w.2
  have away (u:Site)(hu:u∈C∪W):4*d<latticeDist u x ∧ 4*d<latticeDist u y:=by
    have denied: u∉core D P (k+4*d)∪core D Q (k+4*d):=by
      rcases hu with o|w
      · exact fun m=>m.elim (fun p=>o.2 p.2) (fun q=>o.2 q.2)
      exact w.2.2
    constructor
    · by_contra! h
      rw [latticeDist_comm] at h
      exact denied (Or.inl (deepX ((Rect.box_sites x _).symm ▸ h)))
    by_contra! h
    rw [latticeDist_comm] at h
    exact denied (Or.inr (deepY ((Rect.box_sites y _).symm ▸ h)))
  have sub:Z⊆C∪W:=fun _ z=>z.elim Or.inl (fun u=>Or.inr u.1)
  have coverZ (u:Site)(uz:u∈Z):∃j,u∈boxAround (cent j) d:=by
    have ou:=sub uz
    exact cover u (ou.elim (fun c=>c.1) (fun w=>D.self_grow 1 w.1)) (away u ou).1 (away u ou).2
  have free:WindingEvent Z x y:=(priced_corner_free D W (openSites ω) d (r+(h+2)) b
    (panelCorners D cent d) wide tall sc hx.2 hy.2 (fun u wu=>by have e:=away u (Or.inr wu);omega)
    (fun _ w=>w.2.1) good).mp ((signed_four_experiments D P Q (k+4*d) hx hy ω).mp failed)
  obtain ⟨a,p,ins,wind⟩:=free
  obtain ⟨s,start⟩:=coverZ a (ins a p.start_mem_support)
  let : Nonempty (Fin N):=⟨⟨0,np⟩⟩
  let A:=wallAtlas D cent N d r h
  have sw:A.Switches Z:=by
    apply transverse_switches D cent (by omega) lines Z _ dp rp count coverZ
    intro u z zd j i
    rcases z with out|paint
    · exact (out.2 zd).elim
    exact paint.2 (j,i)
  have sizeX (s:ρ):(A.room s).xhi-(A.room s).xlo≤((4*d:ℕ):ℤ):=by
    change (cent s).1+2*d-((cent s).1-2*d)≤((4*d:ℕ):ℤ)
    push_cast;omega
  have sizeY (s:ρ):(A.room s).yhi-(A.room s).ylo≤((4*d:ℕ):ℤ):=by
    change (cent s).2+2*d-((cent s).2-2*d)≤((4*d:ℕ):ℤ)
    push_cast;omega
  apply A.ordinary_vote_of_hard D P Q k (4*d) ω Z (sub.trans support) x y a s _ sizeX sizeY rx ry gx gy _ sw p ins wind
  · change a∈(Rect.box (cent s) (2*d)).sites
    rw [Rect.box_sites]
    exact (show latticeDist _ a≤d from start).trans (by omega)
  intro i z m
  change z∈(Rect.box (vertexCenter cent d r i) (h+1)).sites
  rw [Rect.box_sites]
  exact (show latticeDist _ z≤r from m.1.2.2).trans small

#print axioms filtered_contour_complete
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

