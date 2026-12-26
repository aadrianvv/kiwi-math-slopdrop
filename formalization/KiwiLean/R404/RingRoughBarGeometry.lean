import KiwiLean.R404.RingRoughBarCenters

/-! The vertical probes remain inside the given domain and
are separated by a macroscopic gap. Their enlargement error is
covered by the original port estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

variable {D P Q : Rect} {K n m r : ℕ} {u v z : Site}

theorem segment (m : ℕ) (u : Site) : Segment (rod m u) :=
  Or.inl ⟨rfl,by dsimp [rod,reach];omega⟩

theorem interior (a : interiorMark P D) (sm : reach m < K)
    (hu : u ∈ centers (stretch P K)) : interiorMark (rod m u) (stretch D K) := by
  have step {i j : ℤ} (h : i < j) : i*K+K ≤ j*K := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)
  have old := member.mp hu
  have b := step a.1
  have c := step a.2.1
  have d := step a.2.2.1
  have e := step a.2.2.2
  simp only [stretch,rod,interiorMark,Rect.sites,Set.mem_ofPred_eq] at old ⊢
  omega

theorem close (hit : z ∈ (rod m u).sites) : latticeDist u z ≤ reach m := by
  simp only [rod,Rect.sites,Set.mem_ofPred_eq,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub] at hit ⊢
  omega

theorem disjoint (off : Disjoint P.sites Q.sites) (sm : 2*reach m < K)
    (hu : u ∈ centers (stretch P K)) (hv : v ∈ centers (stretch Q K)) :
    Disjoint (rod m u).sites (rod m v).sites := by
  refine disjoint_left.mpr fun z a b => ?_
  have far := stretch_gap off (show 0 < K by omega) (member.mp hu) (member.mp hv)
  have i := close a
  have j := close b
  rw [latticeDist_comm] at j
  have t := latticeDist_triangle u z v
  omega

theorem geometry (g : Geometry D P Q) (p : interiorMark P D)
    (q : interiorMark Q D) (sm : 2*reach m < K)
    (hu : u ∈ centers (stretch P K)) (hv : v ∈ centers (stretch Q K)) :
    Geometry (stretch D K) (rod m u) (rod m v) :=
  ⟨g.size.stretch (by omega),(interior p (by omega) hu).inside,(interior q (by omega) hv).inside,
    segment ..,segment ..,disjoint g.off sm hu hv⟩

theorem within (hu : u ∈ centers (stretch P K)) (sm : reach m*n ≤ r) :
    (stretch (rod m u) n).sites ⊆ ((stretch P (K*n)).grow r).sites := by
  have h := member.mp hu
  have le (a b : ℤ) (e : a ≤ b) := mul_le_mul_of_nonneg_right e (Int.natCast_nonneg n)
  have a := le _ _ h.1
  have b := le _ _ h.2.1
  have c := le _ _ h.2.2.1
  have d := le _ _ h.2.2.2
  intro z hz
  simp only [stretch,rod,Rect.sites,Set.mem_ofPred_eq,Rect.grow,sub_mul,add_mul,Nat.cast_mul,
    ← mul_assoc] at a b c d hz ⊢
  have t : (reach m:ℤ)*n ≤ (r:ℤ) := by exact_mod_cast sm
  omega

#print axioms geometry
#print axioms within

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
