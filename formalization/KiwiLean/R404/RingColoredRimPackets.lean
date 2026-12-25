import KiwiLean.R404.RingTrueMixedPacketPrice
import KiwiLean.R404.RingBankFootprint
/-! Linearly many true, possibly overlapping, boundary packets: only the
chromatic number of the overlap, not the number of packets, matters. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set MeasureTheory Real Boundary KiwiLean.R404 KiwiLean.R404.Triangular
open scoped BigOperators Classical
theorem openBank_in_packet {V:Set Site} (D:Pointed V) (a b:ℝ):
    D.openArcBank a b ⊆ rimPort D (Icc a b):=by
  rintro x ⟨y,edge,lo,hi⟩
  exact ⟨D.offset (middle x y),⟨lo.le,hi.le⟩,y,edge,D.edge_offset edge.mem⟩
theorem overlap_packet_price {ι κ:Type*} [LinearOrder ι] [Fintype ι] [Fintype κ]
    {V:Set Site} (D:Pointed V)(fin:V.Finite)(E F:Set Site)(I:ι→Set ℝ)(c:ι→κ)
    (fit:∀i,I i⊆Icc 0 (2*π))(ordered:∀i j,i<j→c i=c j→∀a∈I i,∀b∈I j,a≤b)
    (inside:∀i,rimPort D (I i)⊆E)
    (quarter:(siteLaw critical).real (roomPortCross V E F)≤1/4):
    ∑i,(siteLaw critical).real (twoColorPacket D (I i) F)≤4*(Fintype.card κ:ℝ):=by
  classical
  let J (k:κ) (i:ι):Set ℝ:=if c i=k then I i else ∅
  have sub (k:κ)(i:ι):J k i⊆I i:=by by_cases h:c i=k <;> simp [J,h]
  have budget (k:κ):∑i,(siteLaw critical).real (twoColorPacket D (J k i) F)≤4:=by
    apply actual_mixed_packet_price D fin E F _ (fun i=>(sub k i).trans (fit i)) _ _ quarter
    · intro i j ij a ai b bj
      have p:c i=k:=by by_contra no;simp [J,no] at ai
      have q:c j=k:=by by_contra no;simp [J,no] at bj
      exact ordered i j ij (p.trans q.symm) a (sub _ _ ai) b (sub _ _ bj)
    rintro i x ⟨t,tj,y,ex,eq⟩
    exact inside i ⟨t,sub _ _ tj,y,ex,eq⟩
  have zero:twoColorPacket D (∅:Set ℝ) F=∅:=by
    ext ω
    constructor
    · rintro ⟨⟨x,⟨t,empty,_⟩,_⟩,_⟩
      exact empty.elim
    exact False.elim
  have atom (k:κ)(i:ι):(siteLaw critical).real (twoColorPacket D (J k i) F)=
      if c i=k then (siteLaw critical).real (twoColorPacket D (I i) F) else 0:=by
    by_cases h:c i=k <;> simp [J,h,zero]
  calc
    _ = ∑i,∑k,(siteLaw critical).real (twoColorPacket D (J k i) F):=by
      simp only [atom,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    _ = ∑k,∑i,(siteLaw critical).real (twoColorPacket D (J k i) F):=Finset.sum_comm
    _ ≤ ∑_k:κ,(4:ℝ):=Finset.sum_le_sum (fun k _=>budget k)
    _ = _:=by simp [mul_comm]
#print axioms openBank_in_packet
#print axioms overlap_packet_price
end KiwiLean.R398.Arm.Transform.Stop.Peel
