import KiwiLean.R404.MixRoutes

/-! # The protected tracks retain all four regions -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open Five GPSLocal
variable {R Q T m l h N : ℕ} {u v : Fin 4 → Site} {ω ν : Config}
  (P : Span R Q m l h N u v) (A : Base R m h u ω) (B : Crown Q T l h v ω)

namespace Span

def track (i : Fin 4) := A.A.region (A.σ i) ∪ (tube (P.nodes i) h ∪ B.trace i)

include P A in
theorem inner {i j : Fin 4} (ne : i ≠ j) :
    Disjoint (tube (P.nodes i) h) (A.A.region (A.σ j)) := by
  apply disjoint_left.mpr
  intro z hz h'
  let x := cyclic R (A.P.key i)
  have ex : latticeDist 0 x = R := cyclic_dist (A.P.bounds i)
  have apart := A.apart i j ne x (A.land i).target_mem (by omega) z h'
  have localize := P.left i z hz (A.inside j h')
  have d := latticeDist_triangle x (u i) z
  rw [latticeDist_comm x (u i)] at d
  have n : latticeDist (u i) x ≤ h := A.P.near i
  omega

include P B in
theorem outer {i j : Fin 4} (ne : i ≠ j) :
    Disjoint (tube (P.nodes i) h) (B.trace j) := by
  apply disjoint_left.mpr
  intro z hz h'
  let x := cyclic Q (B.P.key i)
  have ex : latticeDist 0 x = Q := cyclic_dist (B.P.bounds i)
  obtain ⟨_,_,p⟩ := B.land i
  have apart := B.apart i j ne x p.target_mem (by omega) z h'
  have out := lt_of_not_ge (show ¬latticeDist 0 z ≤ Q-1 from (B.radial _ h').2)
  have localize := P.right i z hz (by omega)
  have d := latticeDist_triangle x (v i) z
  rw [latticeDist_comm x (v i)] at d
  have n : latticeDist (v i) x ≤ h := B.P.near i
  omega

theorem tracks (rq : R < Q) : Pairwise fun i j => Disjoint (P.track A B i) (P.track A B j) := by
  have off (i j) : Disjoint (A.A.region (A.σ i)) (B.trace j) := by
    apply disjoint_left.mpr
    intro z hz h'
    have inside : latticeDist 0 z ≤ R := A.inside i hz
    exact (B.radial _ h').2 (show latticeDist 0 z ≤ Q-1 by omega)
  intro i j ne
  simp only [track,disjoint_union_left,disjoint_union_right]
  exact ⟨⟨A.A.disjoint (A.σ.injective.ne ne),P.inner A ne,(off j i).symm⟩,
    ⟨(P.inner A ne.symm).symm,P.apart ne,(P.outer B ne.symm).symm⟩,off i j,
    P.outer B ne,B.disjoint ne⟩

theorem range_track (rp : 1 ≤ R) (rq : R < Q) (qt : 2*Q ≤ T) (i : Fin 4) :
    P.track A B i ⊆ boxAround 0 T \ {0} := by
  rintro z (a|b|c)
  · exact ⟨Nat.le_trans (A.inside i a) (by omega),(A.A.colored _ z a).1⟩
  · have d := P.range i z b
    refine ⟨Nat.le_trans d.2.le qt,?_⟩
    rintro (e : z = 0)
    rw [e,latticeDist_self] at d;omega
  refine ⟨(B.radial i c).1,?_⟩
  rintro (e : z = 0)
  exact (B.radial i c).2 (by rw [e];simp [boxAround,latticeDist_self])

end Span

#print axioms Span.tracks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
