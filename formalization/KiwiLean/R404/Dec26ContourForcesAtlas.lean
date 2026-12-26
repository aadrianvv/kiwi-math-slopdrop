import KiwiLean.R404.Dec26AtlasTracking
/-! Full converse to soundness of the weighted positive-grid read: if
the current finite contour component is covered by the switch patches,
one nonzero two-tip winding already forces a (potentially multiply
traversed) nonzero cycle of the finite positive network. This direction
is deterministic: it does not use any gluing or independence estimate. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.Atlas
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical BigOperators
noncomputable section
variable {ρ ι:Type*}(A:Atlas ρ ι)

theorem signed_positive_of_contour [Fintype ι] [Nonempty ι]
    (S Z:Set Site)(sub:Z⊆S)(x y a:Site)(r:ρ)(home:a∈(A.room r).sites)
    (rx:∀s,x∉(A.room s).sites)(ry:∀s,y∉(A.room s).sites)
    (gx:∀i,x∉(A.gate i).sites)(gy:∀i,y∉(A.gate i).sites)(inc:∀i,A.patch i⊆(A.gate i).sites)
    (sw:A.Switches Z)(p:latticeWalkGraph.Walk a a)(openP:∀z∈p.support,z∈Z)(winds:differenceScan p x y≠0):
    A.signedPositive S x y:=by
  by_contra no
  obtain ⟨V,lev⟩:=A.no_vote_phase S x y no
  let M:=∑i,|V i|
  have nonneg:0≤M:=Finset.sum_nonneg fun i _=>abs_nonneg (V i)
  have bound (i:ι):-M≤V i∧V i≤M:=abs_le.mp
    (Finset.single_le_sum (f:=fun a=>|V a|) (fun a _=>abs_nonneg (V a)) (Finset.mem_univ i))
  obtain ⟨t,run,big⟩:=unbounded_actual_winding p openP winds (2*M+7)
  have hist:=A.track_path S Z sub x y a r home rx ry gx gy inc sw V M bound lev run
  exact (not_lt_of_ge (A.history_bound nonneg bound hist)) big

#print axioms signed_positive_of_contour
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.Atlas
