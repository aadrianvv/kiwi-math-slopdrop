import KiwiLean.R404.RingRimClusterPackets
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! # On each sample, the number of opposed packets costs only the product of macrocluster counts
A completely deterministic inequality on the actual finite coloring and true exposed
hexagon edges; no loss proportional to the mesh of the boundary partition. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Classical
theorem cluster_packet_count {ι:Type*} [LinearOrder ι] {V:Set Site} (D:Pointed V)
    (A B:Finset (Set Site))
    (allA:∀X∈A,X⊆V ∧ WalkConnected X) (allB:∀Y∈B,Y⊆V ∧ WalkConnected Y)
    (off:∀X∈A,∀Y∈B,Disjoint X Y)
    (I:ι→Set ℝ) (fit:∀i,I i⊆Icc 0 (2*π)) (sorted:∀i j,i<j→∀a∈I i,∀b∈I j,a≤b)
    (F:Finset ι) (both:∀i∈F,∃X∈A,∃Y∈B,
      (∃a∈I i,rimContact D X a) ∧ (∃b∈I i,rimContact D Y b)) :
    F.card≤2*A.card*B.card:=by
  classical
  let pair: Set Site→Set Site→Finset ι:=fun X Y=>F.filter fun i=>
    (∃a∈I i,rimContact D X a) ∧ (∃b∈I i,rimContact D Y b)
  have sup:F⊆A.biUnion (fun X=>B.biUnion (pair X)):=by
    intro i hi
    obtain ⟨X,x,Y,y,has⟩:=both i hi
    exact Finset.mem_biUnion.mpr ⟨X,x,Finset.mem_biUnion.mpr ⟨Y,y,Finset.mem_filter.mpr ⟨hi,has⟩⟩⟩
  have bound:∀X∈A,∀Y∈B,(pair X Y).card≤2:=by
    intro X x Y y
    exact two_clusters_at_most_two_packets D (allA X x).1 (allB Y y).1 (off X x Y y)
      (allA X x).2 (allB Y y).2 I fit sorted _ fun _ hi=>(Finset.mem_filter.mp hi).2
  have total:=Finset.card_biUnion_le_card_mul A (fun X=>B.biUnion (pair X)) (B.card*2)
    fun X x=>Finset.card_biUnion_le_card_mul B (pair X) 2 (bound X x)
  exact (Finset.card_le_card sup).trans (total.trans_eq (by ring))
#print axioms cluster_packet_count
end KiwiLean.R398.Arm.Transform.Stop.Peel
