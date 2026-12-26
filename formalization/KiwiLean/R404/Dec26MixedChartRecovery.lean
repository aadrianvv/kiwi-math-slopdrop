import KiwiLean.R404.Dec26AtlasRoads
import KiwiLean.R404.Dec26WholeExteriorBlocksWire
import KiwiLean.R404.Dec26ExteriorCollarPiece
/-! Mixed regular/wired relays with *different* hard and soft domains.
At regular gates only the initial local portions of the two road legs
have to be genuinely white on the original coloring. The rest of a
road may escape via the deterministic exterior. A wired gate splices
in the exterior with no probabilistic charge. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def regularObstruction (ω:Config)(c:Site)(r h:ℕ):Prop :=
  ∃a∈boxAround c r,∃b∈boxAround c r,
    (∃u∉boxAround c (h+1),Walk (openSites ω) a u) ∧
    (∃v∉boxAround c (h+1),Walk (openSites ω) b v) ∧
    ¬Walk (openSites ω∩boxAround c (h+1)) a b

private theorem genuine_start {S:Set Site}{ω:Config}{c u v:Site}{r h:ℕ}
    (scale:r≤h+2)(near:u∈boxAround c r)(far:v∉boxAround c (h+2))
    (p:Walk S u v)(raw:S∩boxAround c (h+2)⊆openSites ω):
    ∃a∉boxAround c (h+1),Walk (openSites ω) u a:=by
  obtain ⟨a,dist,path⟩:=walk_first_hit_radius_prefix p
    ((show latticeDist c u≤r from near).trans scale) far
  exact ⟨a,fun e=>by have x:latticeDist c a≤h+1:=e;omega,path.mono raw⟩

theorem mixed_chart_recovery {ι ρ:Type*}
    (A:Atlas ρ ι)(S T:Set Site)(keep:S⊆T)(usable:ρ→Set Site)(parts:∀s,usable s⊆S∩(A.room s).sites)
    (x y:Site)(D:Rect)(ω:Config)(c:ι→Site)(r h:ℕ)(sc:r≤h+1)
    (gate:∀i,A.gate i=Rect.box (c i) (h+1))(patch:∀i,A.patch i⊆boxAround (c i) r)
    (rx:∀s,x∉(A.room s).sites)(ry:∀s,y∉(A.room s).sites)(gx:∀i,x∉(A.gate i).sites)(gy:∀i,y∉(A.gate i).sites)
    (mask:Atlas.Leg ρ ι→Prop)
    (separate:∀e:Atlas.Leg ρ ι, mask e→(A.patch e.2.1).Nonempty→(A.patch e.2.2).Nonempty→
      Disjoint (A.patch e.2.1) (boxAround (c e.2.2) (h+2)) ∧ Disjoint (A.patch e.2.2) (boxAround (c e.2.1) (h+2)))
    (conditions:∀i, (S∩boxAround (c i) (h+2)⊆openSites ω ∧
      (∀a∈A.patch i,a∈S → openSites ω∩boxAround (c i) (h+1)⊆T) ∧ ¬regularObstruction ω (c i) r h) ∨
      (A.patch i∩S ⊆D.sitesᶜ ∧ (A.gate i).smallFor D ∧ (A.gate i).sites\D.sites⊆T)):
    loopVote Atlas.legL Atlas.legR (A.legWeight x y) (fun e:Atlas.Leg ρ ι=>mask e ∧
      across (usable e.1) (A.patch e.2.1) (A.patch e.2.2)) → WindingEvent T x y:=by
  let L:=fun i=>{a∈A.patch i|∃v∉boxAround (c i) (h+2), Walk S a v}
  have near (i:ι){a:Site}(mem:a∈A.patch i):a∈(A.gate i).sites:=by
    rw [gate i,Rect.box_sites]
    exact (show latticeDist _ a≤r from patch i mem).trans sc
  apply weighted_loop_realized _ _ _ _ L (fun i a=>twoPhase (A.gate i) x y a) T x y
  · intro i a la
    obtain ⟨_,_,p⟩:=la.2
    exact keep p.1
  · intro i a la b lb
    obtain ⟨u,uu,pu⟩:=la.2
    obtain ⟨v,vv,pv⟩:=lb.2
    have link:Walk (T∩(A.gate i).sites) a b:=by
      rcases conditions i with ⟨raw,allow,good⟩|⟨pure,small,out⟩
      · have au:=genuine_start (by omega:r≤h+2) (patch i la.1) uu pu raw
        have bv:=genuine_start (by omega:r≤h+2) (patch i lb.1) vv pv raw
        have yes:Walk (openSites ω∩boxAround (c i) (h+1)) a b:=by
          by_contra miss
          exact good ⟨a,patch i la.1,b,patch i lb.1,au,bv,miss⟩
        apply yes.mono
        intro z hz
        exact ⟨allow a la.1 pu.1 hz,by rw [gate i,Rect.box_sites];exact hz.2⟩
      have g:=exterior_connected (A.gate i) D small a ⟨near i la.1,pure ⟨la.1,pu.1⟩⟩ b ⟨near i lb.1,pure ⟨lb.1,pv.1⟩⟩
      have sub:(A.gate i).sites\D.sites ⊆ T∩(A.gate i).sites:=fun _ z=>⟨out z,z.1⟩
      exact g.mono sub
    obtain ⟨p,hp⟩:=graph_path_of_walk link
    exact ⟨p,fun z hz=>(hp z hz).1,signed_room_weight p _ x y (gx i) (gy i) (fun z hz=>(hp z hz).2)⟩
  · rintro ⟨k,i,j⟩ ⟨allowed,a,ma,b,mb,leg⟩
    have dist:=separate (k,i,j) allowed ⟨a,ma⟩ ⟨b,mb⟩
    have link:=leg.mono (parts k)
    have src:a∈L i:=⟨ma,b,disjoint_left.mp dist.2 mb,link.mono inter_subset_left⟩
    have dst:b∈L j:=⟨mb,a,disjoint_left.mp dist.1 ma,link.symm.mono inter_subset_left⟩
    obtain ⟨p,hp⟩:=graph_path_of_walk link
    refine ⟨a,src,b,dst,p,fun z hz=>keep (hp z hz).1,?_⟩
    change differenceScan p x y=offset (A.room k) (A.gate j) x y - offset (A.room k) (A.gate i) x y+
      twoPhase (A.gate j) x y b-twoPhase (A.gate i) x y a
    have mid:=signed_room_weight p (A.room k) x y (rx k) (ry k) (fun z hz=>(hp z hz).2)
    have start:=offset_at (A.room k) (A.gate i) x y (rx k) (ry k) (gx i) (gy i)
      (show a∈(A.room k).sites∩(A.gate i).sites from ⟨(hp a p.start_mem_support).2,near i ma⟩)
    have stop:=offset_at (A.room k) (A.gate j) x y (rx k) (ry k) (gx j) (gy j)
      (show b∈(A.room k).sites∩(A.gate j).sites from ⟨(hp b p.end_mem_support).2,near j mb⟩)
    omega

#print axioms mixed_chart_recovery
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles

