import KiwiLean.R404.RingRoughMeshSlide

/-! Transfer strict radial comparisons to the underlying real mesh.
The two extra slacks are used before applying any regularity argument. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock Corridor Seam.Arms
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

private theorem two_losses {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A B C : Set Ω} {ε : ℝ} (a : μ.real (A \ B) ≤ ε/2) (b : μ.real (B \ C) ≤ ε/2) :
    μ.real (A \ C) ≤ ε := by
  have sub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x h
    exact (em (x ∈ B)).elim (fun k => .inr ⟨k,h.2⟩) (fun k => .inl ⟨h.1,k⟩)
  exact (measureReal_mono sub).trans
    ((measureReal_union_le ..).trans ((add_le_add a b).trans_eq (add_halves ε)))

theorem RadialComparison.regrid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts)
    {G : ℕ → Ω → Config} (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {R S : ℕ → ℝ} (ri : Tendsto R atTop atTop) (si : Tendsto S atTop atTop)
    (close : ∀ᶠ n in atTop, |R n-S n| ≤ 1) {z : ℕ → Site} (cmp : RadialComparison μ G S z) :
    RadialComparison μ G R z := by
  intro i j u v ε ip ij wide vu ep
  obtain ⟨b,ib,bj⟩ := exists_between ij
  obtain ⟨a,ia,ab⟩ := exists_between ib
  obtain ⟨q,vq,qu⟩ := exists_between vu
  obtain ⟨p,qp,pu⟩ := exists_between qu
  have tb : 4*b < q := by linarith
  have ta : 4*a < p := by linarith
  have half := half_pos ep
  obtain ⟨O,read,br⟩ := cmp (ip.trans ia) ab tb qp half
  have reverse : ∀ᶠ n in atTop, |S n-R n| ≤ 1 := close.mono fun _ h => by rwa [abs_sub_comm]
  refine ⟨O,read,?_⟩
  filter_upwards [br,mesh_slide charts law si close z ip ia ta pu half,
    mesh_slide charts law ri reverse z (ip.trans ib) bj wide vq half] with n ok l r
  exact ⟨two_losses l ok.1,two_losses ok.2 r⟩

#print axioms RadialComparison.regrid
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
