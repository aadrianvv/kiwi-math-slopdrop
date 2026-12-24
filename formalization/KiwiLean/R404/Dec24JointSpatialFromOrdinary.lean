import KiwiLean.R404.Dec24JointSpatialFourierCore
import KiwiLean.R404.Dec24NativeFisherSuppliers
import KiwiLean.R404.Dec24SpatialCutoffArm
import KiwiLean.R404.Dec24FiniteRadiusFromCritical

/-! Assemble the spatial/Fourier premises without any further local-limit,
Fourier, finite-cluster tail, or cutoff-moment hypothesis. The remaining
cofinal Eq(6) geometric inputs and the ordinary cited percolation laws
are explicit. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory OrdinaryArms Clock
open scoped ENNReal Topology

theorem goodSpatialCutoff_of_eq6 {ε q g η c d : ℝ} (P : PublishedStrips ε q g η)
    (amp : PublishedLengthAmplification) (oneWord : PublishedOneWord) (hd : 0<d)
    (sharp4 : PowerOrder (fun R => Clock.weight (diskExit R)) c)
    (sharp1 : Tendsto (fun r : ℝ => r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d))
    {σ : Type*} {lam : ℝ} (paths : σ → NearCriticalSpatialPath lam) (K : ℝ)
    (joint : ∀ (m : ℕ), 0<m → ∀ y : Fin m → ℝ×ℝ,
      spatialInterior K y → SpatialEq6Inputs paths K y) :
    GoodSpatialCutoff paths K := by
  obtain ⟨B,hB,H⟩ := spatialCutoffArm_from_nolin P amp oneWord hd sharp4 sharp1 paths K
  exact ⟨B,hB,H,joint⟩

theorem jointSpatialFourier_of_ordinary
    (radius : ∃ A B c : ℝ, 0≤A ∧ 0≤B ∧ 0<c ∧
      ∀ p : Set.Icc (0:ℝ) 1, FiniteRadiusPowerInputs p A B c)
    (good : ∀ (lam : ℝ) (P : Bool → NearCriticalSpatialPath lam),
      ∀ L : ℝ, ∃ K≥L, GoodSpatialCutoff P K)
    (fisher : ∀ (lam : ℝ) (P : NearCriticalSpatialPath lam), UniformOrdinaryFisher P.p) :
    JointSpatialFourierInputs := by
  obtain ⟨A,B,c,hA,hB,hc,h⟩ := radius
  intro lam P
  exact ⟨A,B,c,hA,hB,hc,
    fun j => Eventually.of_forall fun R => h ((P j).p R),
    good lam P,fun j => windowShellEstimates_from_ordinary (P j) (fisher lam (P j))⟩

#print axioms goodSpatialCutoff_of_eq6
#print axioms jointSpatialFourier_of_ordinary
end KiwiLean.R404.Triangular
end
