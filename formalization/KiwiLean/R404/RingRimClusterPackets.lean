import KiwiLean.R398.KSHexOpposite
/-! # Two fixed macroscopic clusters cannot keep sharing disjoint source rim packets
The same realization and the literal exposed midpoint banks are used throughout.
Each ordered orientation can occur in at most one packet; there are two orientations.
We require neither regular geometry of the board nor a distribution on its colors. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Classical
def rimContact {V:Set Site} (D:Pointed V) (A:Set Site) (a:ℝ):Prop :=
  ∃ x∈A,∃y,Exposed V x y ∧ D.edge a=middle x y
def WalkConnected (A:Set Site):Prop:=∀x∈A,∀y∈A,Walk A x y
theorem rim_interlace_impossible {V A B:Set Site} (D:Pointed V)
    (va:A⊆V) (vb:B⊆V) (dis:Disjoint A B) (ja:WalkConnected A) (jb:WalkConnected B)
    {a b c d:ℝ} (a0:0≤a) (ab:a≤b) (bc:b≤c) (cd:c≤d) (d1:d≤2*π)
    (ha:rimContact D A a) (hb:rimContact D B b) (hc:rimContact D A c) (hd:rimContact D B d):False:=by
  obtain ⟨x,xa,x',ex,mx⟩:=ha
  obtain ⟨y,yb,y',ey,my⟩:=hb
  obtain ⟨s,sa,s',es,ms⟩:=hc
  obtain ⟨v,vb',v',ev,mv⟩:=hd
  let z:Triple:=![a,b,c]
  exact KS.Hex.opposite_closed_arc_crossings_disjoint (D:=D) (z:=z) va vb dis
    ⟨x',ex,a,⟨a0,le_rfl⟩,mx⟩ ⟨s',es,c,⟨bc,le_rfl⟩,ms⟩
    ⟨y',ey,b,⟨ab,le_rfl⟩,my⟩ ⟨v',ev,d,⟨cd,d1⟩,mv⟩ (ja _ xa _ sa) (jb _ yb _ vb')
def orderedRimPacket {V:Set Site} (D:Pointed V) (A B:Set Site) (I:Set ℝ):Prop :=
  ∃a∈I,∃b∈I,a≤b ∧ rimContact D A a ∧ rimContact D B b
theorem ordered_rim_packets_subsingleton {ι:Type*} [LinearOrder ι] {V A B:Set Site} (D:Pointed V)
    (va:A⊆V) (vb:B⊆V) (dis:Disjoint A B) (ja:WalkConnected A) (jb:WalkConnected B)
    (I:ι→Set ℝ) (fit:∀i,I i⊆Icc 0 (2*π)) (sorted:∀i j,i<j→∀a∈I i,∀b∈I j,a≤b) :
    {i|orderedRimPacket D A B (I i)}.Subsingleton:=by
  have polar {i j:ι} (ij:i<j) (one:orderedRimPacket D A B (I i)) (two:orderedRimPacket D A B (I j)):False:=by
    obtain ⟨a,ai,b,bi,ab,xa,yb⟩:=one
    obtain ⟨c,cj,d,dj,cd,xc,yd⟩:=two
    exact rim_interlace_impossible D va vb dis ja jb (fit i ai).1 ab (sorted i j ij _ bi _ cj)
      cd (fit j dj).2 xa yb xc yd
  intro i hi j hj
  exact le_antisymm (le_of_not_gt (fun h=>polar h hj hi)) (le_of_not_gt (fun h=>polar h hi hj))
theorem two_clusters_at_most_two_packets {ι:Type*} [LinearOrder ι] {V A B:Set Site} (D:Pointed V)
    (va:A⊆V) (vb:B⊆V) (dis:Disjoint A B) (ja:WalkConnected A) (jb:WalkConnected B)
    (I:ι→Set ℝ) (fit:∀i,I i⊆Icc 0 (2*π)) (sorted:∀i j,i<j→∀a∈I i,∀b∈I j,a≤b)
    (F:Finset ι) (both:∀i∈F,(∃a∈I i,rimContact D A a) ∧ (∃b∈I i,rimContact D B b)):
    F.card≤2:=by
  classical
  let P:=fun i=>orderedRimPacket D A B (I i)
  have one: (F.filter P).card≤1:=Finset.card_le_one.mpr fun i hi j hj=>
    ordered_rim_packets_subsingleton D va vb dis ja jb I fit sorted
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have reverse {i} (mem:i∈F) (no:¬P i):orderedRimPacket D B A (I i):=by
    obtain ⟨⟨a,ai,ax⟩,b,bi,bx⟩:=both i mem
    exact ⟨b,bi,a,ai,(lt_of_not_ge (fun h=>no ⟨a,ai,b,bi,h,ax,bx⟩)).le,bx,ax⟩
  have two: (F.filter fun i=>¬P i).card≤1:=Finset.card_le_one.mpr fun i hi j hj=>
    ordered_rim_packets_subsingleton D vb va dis.symm jb ja I fit sorted
      (reverse (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      (reverse (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
  have sum:=F.card_filter_add_card_filter_not P
  omega
#print axioms two_clusters_at_most_two_packets
end KiwiLean.R398.Arm.Transform.Stop.Peel
