import KiwiLean.R404.Dec25CorridorPhysicalArmDrawings

/-! A genuinely buffered test by four geometric quads implies ordinary
lattice face arms of the original shared coloring, at each sufficiently
fine mesh. Only quads of the SAME color need lie apart. Each quad
enters the inner mask and leaves the outer mask; the resulting arm
stops on the inside of a true hex face on both sides. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock GPSQuad Metric
open scoped Classical Topology

theorem clipped_walk {V I O:Set Site}{x y:Site}(h:Walk V x y)(xi:x∈I)(yo:y∉O)
    (pad:I⊆O)(rim:∀a∈I,∀b,adjacent a b → b∈O):
    ∃a b, (∃f∈I,adjacent a f) ∧ (∃d∉O,adjacent b d) ∧ Walk ((V∩O)\I) a b:=by
  rcases h.stay_or_first_exit (pad xi) with free|⟨b,d,upto,adj,_,outside⟩
  · exact (yo free.target_mem.2).elim
  have bi:b∈Iᶜ:=fun bI=>outside (rim b bI d adj)
  rcases upto.symm.stay_or_first_exit bi with bare|⟨a,f,part,edge,_,inside⟩
  · exact (bare.target_mem.2 xi).elim
  exact ⟨a,b,⟨f,not_not.mp inside,edge⟩,⟨d,outside,adj⟩,part.symm⟩

theorem four_window_faces {s:ℕ}{O:Set Site}(pad:boxAround 0 s⊆O)
    (rim:∀a∈boxAround 0 s,∀b,adjacent a b → b∈O)
    (V:Fin 4→Set Site)(φ:Bool)(u:Config)
    (same:∀i j,i≠j → parityColor φ i=parityColor φ j → Disjoint (V i) (V j))
    (ports:∀i j:Fin 4,i<j→∀ a∈V i,a∉boxAround 0 s→(∃f∈boxAround 0 s,adjacent a f)→
      ∀b∈V j,b∉boxAround 0 s→(∃f∈boxAround 0 s,adjacent b f)→Nolin.rimKey (s+1) a<Nolin.rimKey (s+1) b)
    (hit:∀i,∃x∈boxAround 0 s,∃y∉O,Walk ({z|u z=parityColor φ i}∩V i) x y):u∈literalAnnulus O s:=by
  choose x xi y yo w using hit
  choose a b inn out paths using fun i=>clipped_walk (w i) (xi i) (yo i) pad rim
  choose p hp using fun i=>LatticeWalkGraph.walk_with_support (paths i)
  have keep(i:Fin 4)(z:Site)(hz:z∈(p i).bypass.support):
      (u z=parityColor φ i ∧ z∈V i) ∧ z∈O ∧ z∉boxAround 0 s:=by
    obtain ⟨⟨co,o⟩,outside⟩:=hp i z ((p i).support_bypass_subset_support hz)
    exact ⟨co,o,outside⟩
  have start(i:Fin 4):=keep i (a i) (p i).bypass.start_mem_support
  refine ⟨⟨φ,a,b,inn,out,fun i j ij=>ports i j ij _ (start i).1.2 (start i).2.2 (inn i)
      _ (start j).1.2 (start j).2.2 (inn j),fun i=>(p i).bypass,fun i=>(p i).bypass_isPath,?_,?_⟩⟩
  · intro i j ij
    apply disjoint_left.mpr
    intro z zi zj
    have vi:=(keep i z zi).1
    have vj:=(keep j z zj).1
    exact disjoint_left.mp (same i j ij (vi.1.symm.trans vj.1)) vi.2 vj.2
  intro i z h
  have e:=keep i z h
  exact ⟨e.2.1,e.2.2,e.1.1⟩

def exactColour (u:Config)(b:Bool):Config:=fun z=>decide (u z=b)
theorem finite_geometric_quads {s:ℕ}{O:Set Site}(pad:boxAround 0 s⊆O)
    (rim:∀a∈boxAround 0 s,∀b,adjacent a b→b∈O)
    {R e:ℝ}(rp:0 < R)(fine:(4/3:ℝ)/R<e)
    (Q:Fin 4→Quad GPSPlane.Plane)(φ:Bool)(u:Config)
    (same:∀i j,i≠j → parityColor φ i=parityColor φ j →
      Disjoint (thickening e (rectangle (Q i))) (thickening e (rectangle (Q j))))
    (inward:∀i,endTiles R (Q i) false⊆boxAround 0 s)(outward:∀i,Disjoint (endTiles R (Q i) true) O)
    (ports:∀i j:Fin 4,i<j→∀ a,scaled R a∈thickening e (rectangle (Q i))→
      a∉boxAround 0 s→(∃f∈boxAround 0 s,adjacent a f)→
      ∀b,scaled R b∈thickening e (rectangle (Q j))→b∉boxAround 0 s→(∃f∈boxAround 0 s,adjacent b f)→
        Nolin.rimKey (s+1) a<Nolin.rimKey (s+1) b)
    (hit:∀i,crossed (region R (exactColour u (parityColor φ i))) (Q i)):
    u∈literalAnnulus O s:=by
  let V:=fun i=>frame R e (Q i)
  apply four_window_faces pad rim V φ u _ _ _
  · intro i j ij col
    apply disjoint_left.mpr
    intro z a b
    exact disjoint_left.mp (same i j ij col) (a (center_mem_tile _ _)) (b (center_mem_tile _ _))
  · intro i j ij a ai na fa b bj nb fb
    exact ports i j ij a (ai (center_mem_tile _ _)) na fa b (bj (center_mem_tile _ _)) nb fb
  intro i
  obtain ⟨a,ma,b,mb,w⟩:=discrete_of_crossed rp fine (Q i) _ (hit i)
  refine ⟨a,inward i ma,b,fun o=>disjoint_left.mp (outward i) mb o,w.mono ?_⟩
  intro z hz
  exact ⟨of_decide_eq_true hz.1,hz.2⟩

#print axioms clipped_walk
#print axioms four_window_faces
#print axioms finite_geometric_quads
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
