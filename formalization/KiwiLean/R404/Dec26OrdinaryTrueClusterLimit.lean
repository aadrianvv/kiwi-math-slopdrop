import KiwiLean.R404.Dec26OrdinaryTrueCommonPanels
import KiwiLean.R404.Dec26OrdinaryLimitFootprints

/-! All *actual* macroscopic hex-cluster slots in any common weak limit
are closed continua of at least the source cutoff, unless they are the
distinguished disconnected padding.  Neither simplicity of the boundary
nor any unproved percolation scaling law is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory Metric TopologicalSpace RimRead.CCKRoom KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open KiwiLean.R404.OrdinaryListLimit
open scoped ENNReal Topology Classical
attribute [local instance] coordMeas coordBorel

theorem serial_genuine (n:ℕ)(V:Set Site)(fin:V.Finite)(d:ℝ)(w:Config)(j:ℕ) :
    trueRedSequence n V fin d w j ∈ genuineSlot cckPad d := by
  obtain eq | member := serial_on_or_pad n V fin d w j
  · exact Or.inl eq
  · change serialRead (rawRedBag n V fin d w) j ∈ (rawRedBag n V fin d w).carrier at member
    have proof (C:PointCloud)(m:C∈rawRedBag n V fin d w):
        IsPreconnected (C:Set (ℝ×ℝ)) ∧ d≤diam (C:Set (ℝ×ℝ)) := by
      obtain ⟨i,rfl⟩:=m
      exact ⟨physical_component_connected (mesh_pos n) _ i.val,i.property.2⟩
    exact Or.inr (proof _ member)

theorem true_cluster_support
    (V:ℕ→ℕ→Set Site)(f:∀i n,(V i n).Finite)(d:ℕ→ℝ)(c:ℕ→Bool)(k:ℕ→ℕ)
    (Q:ProbabilityMeasure (ℕ→ℕ→PointCloud))
    (lim:Tendsto ((fullPanelLaw V f d c) ∘ k) atTop (𝓝 Q)) :
    ∀ᵐ a ∂(Q:Measure (ℕ→ℕ→PointCloud)), ∀ i j,a i j=cckPad ∨
      IsPreconnected (a i j:Set (ℝ×ℝ)) ∧ d i≤diam (a i j:Set (ℝ×ℝ)) := by
  let S : Set (ℕ→ℕ→PointCloud) := fun a=>∀i j,a i j∈genuineSlot cckPad (d i)
  have eq : S=⋂i,⋂j,(fun a:ℕ→ℕ→PointCloud=>a i j) ⁻¹' genuineSlot cckPad (d i) := by
    ext x
    simp only [mem_iInter,mem_preimage]
    rfl
  have closed : IsClosed S := by
    rw [eq]
    exact isClosed_iInter fun i=>isClosed_iInter fun j=>
      (closed_genuine_slot _ _).preimage ((continuous_apply j).comp (continuous_apply i))
  refine closed_aesupport_of_weak _ Q lim closed ?_
  intro n
  let m:=k n
  change (siteLaw critical).map (sameFieldPanel V f d c m) Sᶜ=0
  rw [Measure.map_apply (sameFieldPanel_measurable V f d c m) closed.measurableSet.compl]
  suffices sameFieldPanel V f d c m ⁻¹' Sᶜ=∅ by rw [this,measure_empty]
  exact eq_empty_iff_forall_notMem.mpr fun w bad=>bad (fun i j=>serial_genuine m _ (f i m) (d i) _ j)

#print axioms true_cluster_support
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end



