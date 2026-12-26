import KiwiLean.R404.RingRoughFreeSeparate

/-! Panels on spatially disjoint families of domains are
independent in every common positive dilation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

namespace Query
variable {ι : Type} [Fintype ι] {F : ι → Query} {n : ℕ}

theorem vote_local (T : Query) {ω ν : Config}
    (h : ∀ x ∈ (stretch T.D n).sites, ω x = ν x) :
    ω ∈ T.vote n ↔ ν ∈ T.vote n := by
  obtain ⟨D,P,Q,b,_⟩ := T
  have eq : (stretch D n).sites ∩ {z | ω z = b} = (stretch D n).sites ∩ {z | ν z = b} := by
    ext x
    exact ⟨fun m => ⟨m.1,(h x m.1).symm.trans m.2⟩,
      fun m => ⟨m.1,(h x m.1).trans m.2⟩⟩
  cases b <;> simp only [vote,event,signed,openPath,Bool.false_eq_true,ite_true,ite_false,
    mem_compl_iff,Set.mem_ofPred_eq,eq]

theorem panel_ms (F : ι → Query) (n : ℕ) : MeasurableSet (panel F n) := by
  rw [panel,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  obtain ⟨D,P,Q,b,_⟩ := F i
  cases b
  · exact (path_ms ..).compl
  exact path_ms ..

theorem panel_split (F : ι → Query) {A : Set ι}
    (off : ∀ i ∈ A, ∀ j ∈ Aᶜ, Disjoint (F i).D.sites (F j).D.sites) (np : 0 < n) :
    mass (panel F n) =
      mass (panel (fun i : A => F i) n) * mass (panel (fun j : (Aᶜ : Set ι) => F j) n) := by
  let U := ⋃ j : (Aᶜ : Set ι), (stretch (F j).D n).sites
  let g := fun p : Config × Config => refresh U p.1 p.2
  have pull : g ⁻¹' panel F n =
      panel (fun i : A => F i) n ×ˢ panel (fun j : (Aᶜ : Set ι) => F j) n := by
    ext p
    have l (i : A) : g p ∈ (F i).vote n ↔ p.1 ∈ (F i).vote n := by
      apply vote_local
      intro x hx
      apply refresh_out
      intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (stretch_apart (off i i.property j j.property) np) hx hj
    have r (j : (Aᶜ : Set ι)) : g p ∈ (F j).vote n ↔ p.2 ∈ (F j).vote n :=
      vote_local _ fun _ hx => refresh_in (mem_iUnion.mpr ⟨j,hx⟩) _ _
    constructor
    · exact fun h => ⟨fun i => (l i).mp (h i), fun j => (r j).mp (h j)⟩
    rintro ⟨u,v⟩ i
    by_cases h : i ∈ A
    · exact (l ⟨i,h⟩).mpr (u _)
    exact (r ⟨i,h⟩).mpr (v _)
  unfold mass
  have mp := refresh_preserves U
  rw [← mp.measureReal_preimage (panel_ms F n).nullMeasurableSet,pull,measureReal_def,
      Measure.prod_prod,ENNReal.toReal_mul]
  rfl

#print axioms panel_split
end Query

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
