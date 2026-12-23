import KiwiLean.R404.Dec23GPSMultiSwitch
import KiwiLean.R404.Dec23GPSMonotoneBalls

/-! Composition on the same initial physical coloring. Only actually fired
sites are filled in the favorable color. Other potential marks remain ordinary
unmodified critical sites; the network of macroscopic original clusters
therefore does NOT require convergence of a random deleted-hole domain.
This works for open growth and, by changing b, for closed growth. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork
open GPSLocal

private theorem point_colours (G:Finset Site) (D:Set Site) (r:ℕ) (u st:Config) (b:Bool)
    (turned:∀i∈G,st i=b) (rest:∀z∈D,z∉G→st z=u z):
    coloured G ∅ r D u st b={z|z∈D ∧ st z=b}:=by
  ext z
  have H (i:Site):z∈footprint ∅ r i ↔ z=i:=by simp [footprint]
  constructor
  · rintro ⟨zd,⟨initial,away⟩|⟨i,ig,atI,bit⟩⟩
    · exact ⟨zd,(rest z zd (fun h=>away z h ((H z).mpr rfl))).trans initial⟩
    · exact ⟨zd,((H i).mp atI) ▸ bit⟩
  · rintro ⟨zd,bit⟩
    by_cases inG:z∈G
    · exact ⟨zd,Or.inr ⟨z,inG,(H z).mpr rfl,turned z inG⟩⟩
    · exact ⟨zd,Or.inl ⟨(rest z zd inG).symm.trans bit,fun i hi hz=>inG (((H i).mp hz).symm ▸ hi)⟩⟩

private theorem disk_colours (F G:Finset Site) (sub:G⊆F) (D:Set Site) (r:ℕ) (u st:Config) (b:Bool)
    (turned:∀i∈G,st i=b) (room:∀i∈F,boxAround i r⊆D):
    coloured G G r D u st b={z|z∈D ∧ u z=b}∪fillBalls (fun i:F=>boxAround i.val r) (fun i=>decide (i.val∈G)):=by
  ext z
  have H (i:Site) (ig:i∈G):z∈footprint G r i ↔ z∈boxAround i r:=by simp [footprint,ig]
  constructor
  · rintro ⟨zd,⟨initial,_⟩|⟨i,ig,hz,_⟩⟩
    · exact Or.inl ⟨zd,initial⟩
    · exact Or.inr ⟨⟨i,sub ig⟩,decide_eq_true ig,(H i ig).mp hz⟩
  · rintro (⟨zd,old⟩|⟨i,hi,hz⟩)
    · by_cases occurs:∃i∈G,z∈footprint G r i
      · obtain ⟨i,ig,atI⟩:=occurs;exact ⟨zd,Or.inr ⟨i,ig,atI,turned _ ig⟩⟩
      · exact ⟨zd,Or.inl ⟨old,fun i ig h=>occurs ⟨i,ig,h⟩⟩⟩
    · have ig:i.val∈G:=of_decide_eq_true hi
      exact ⟨room _ i.prop hz,Or.inr ⟨i.val,ig,(H _ ig).mpr hz,turned _ ig⟩⟩

/-- Literal prelimit gated sites to the unchanged-critical macroscopic
component graph; the single graph is fixed for all fired subfamilies. -/
theorem actual_mark_to_initial_clusters (F:Finset Site) {r t h:ℕ} (size:r+1+1<t)
    (D A Z:Set Site) (u:Config) (b:Bool)
    (room:∀i∈F,boxAround i t⊆D)
    (space:∀i∈F,∀j∈F,i≠j→Disjoint (boxAround i t) (boxAround j r))
    (endA:∀i∈F,∀z∈A,t≤latticeDist i z) (endZ:∀i∈F,∀z∈Z,t≤latticeDist i z)
    (armed:∀i∈F,physicalArms i t u)
    (regular:∀i∈F,¬∃w:Nolin.MixedWord 5,shiftConfig i u∈Nolin.relaxedEvent w (r+1) t)
    (az:apart h A Z) (atPort:∀i:F,apart h A (collar (boxAround i.val r)))
    (portZ:∀i:F,apart h (collar (boxAround i.val r)) Z)
    (distinct:∀i j:F,i≠j→apart h (collar (boxAround i.val r)) (collar (boxAround j.val r))) :
    let N:=macroPortNet (fun i:F=>boxAround i.val r) {z|z∈D ∧ u z=b} A Z h
    ∀G:Finset Site,G⊆F→∀st:Config,(∀i∈G,st i=b)→(∀z∈D,z∉G→st z=u z)→
        (paths {z|z∈D ∧ st z=b} A Z ↔ N.accepts (fun i=>decide (i.val∈G))) :=by
  intro N G sub st turned rest
  let B:=fun i:F=>boxAround i.val r
  let U:Set Site:={z|z∈D ∧ u z=b}
  have inside (i:Site) (hi:i∈F):boxAround i r⊆D:=fun z hz=>room _ hi ((show latticeDist i z≤r from hz).trans (by omega))
  have one:paths (coloured G ∅ r D u st b) A Z ↔ paths (coloured G G r D u st b) A Z:=by
    have same {x y:Site} (ax:x∈A) (zy:y∈Z):Walk (coloured G ∅ r D u st b) x y ↔ Walk (coloured G G r D u st b) x y:=
      point_cloud_iff_disks G size D u st b (fun i hi=>room _ (sub hi))
        (fun i hi j hj ne=>space i (sub hi) j (sub hj) ne)
        (fun i hi=>⟨endA _ (sub hi) _ ax,endZ _ (sub hi) _ zy⟩) (fun i hi=>armed _ (sub hi)) (fun i hi=>regular _ (sub hi))
    exact ⟨fun ⟨x,ax,y,zy,w⟩=>⟨x,ax,y,zy,(same ax zy).mp w⟩,fun ⟨x,ax,y,zy,w⟩=>⟨x,ax,y,zy,(same ax zy).mpr w⟩⟩
  rw [←point_colours G D r u st b turned rest,one,disk_colours F G sub D r u st b turned inside]
  have sep (i j:F) (x y:Site) (xi:x∈B i) (yj:y∈B j) (ad:adjacent x y):i=j:=by
    by_contra ne
    have d:= (latticeDist_triangle i.val x y).trans (Nat.add_le_add (show latticeDist i.val x≤r from xi) (adjacent_latticeDist_le_one ad))
    exact disjoint_left.mp (space i i.prop j j.prop (fun e=>ne (Subtype.ext e))) (show y∈boxAround i.val t from d.trans (by omega)) yj
  have left (i:F):Disjoint A (B i):=disjoint_left.mpr fun z az hz=>by
    have u1:=endA i i.prop z az;have u2:latticeDist i.val z≤r:=hz;omega
  have right (i:F):Disjoint Z (B i):=disjoint_left.mpr fun z zz hz=>by
    have u1:=endZ i i.prop z zz;have u2:latticeDist i.val z≤r:=hz;omega
  have conn (i:F) (x:Site) (hx:x∈B i):Walk (B i) x i.val:=walk_boxAround hx (by simp [B,boxAround,latticeDist_self])
  exact (monotone_ball_graph B Subtype.val conn sep U A Z left right _).trans
    (congrArg (fun M:Net F=>M.accepts (fun i:F=>decide (i.val∈G))) (separated_port_graph B U A Z h az atPort portZ distinct)).to_iff

#print axioms actual_mark_to_initial_clusters
end KiwiLean.R404.Triangular.GPSNetwork
