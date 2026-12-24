import KiwiLean.R404.Dec24UniformDyadicFisher
import KiwiLean.R398.CrosscutSeparation
import KiwiLean.R404.Dec24ShellInputCore

/-! Assemble the exact reference and compact-window shell suppliers from
only the uniform ordinary percolation inputs. Both geometric FISHER
hypotheses are provided by the existing rank-16 native lattice proofs. -/
noncomputable section
open Filter Set
open scoped Real
namespace KiwiLean.R404.Triangular

theorem UniformOrdinaryFisher.nativeDyadic {p : ℝ → Set.Icc (0:ℝ) 1}
    (H : UniformOrdinaryFisher p) : UniformActualDyadicBounds p :=
  uniform_actual_dyadic_of_ordinary p H (fun _ hs r => ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩)

theorem referenceFourier_from_ordinary
    (H : ∀ s : ℝ, s=1 ∨ s= -1 → UniformOrdinaryFisher (nearCriticalProbability s)) :
    ReferenceFourierInputs := by
  intro s hs j D hD
  simpa only [shellVolumePower] using (H s hs).nativeDyadic j D hD

theorem windowShellEstimates_from_ordinary {lam:ℝ} (P : NearCriticalSpatialPath lam)
    (H : UniformOrdinaryFisher P.p) : HasWindowShellEstimates P := by
  intro j
  let e := armExponent+volumeExponent*(1+(j:ℝ))
  let D := e/volumeExponent+1
  have he : 0≤e := by unfold e armExponent volumeExponent; positivity
  have hD : 0≤D := by unfold D; positivity [volumeExponent_pos]
  have gap : 0 < volumeExponent*D-(armExponent+volumeExponent*(1+(j:ℝ))) := by
    change 0<volumeExponent*(e/volumeExponent+1)-e
    have E : volumeExponent*(e/volumeExponent+1)-e=volumeExponent := by field_simp [volumeExponent_pos.ne']; ring
    rw [E]; exact volumeExponent_pos
  obtain ⟨C,U,hC,hU,h⟩ := H.nativeDyadic j D hD
  exact ⟨D,C,U,hD,hC,hU,gap,h⟩

#print axioms UniformOrdinaryFisher.nativeDyadic
#print axioms referenceFourier_from_ordinary
#print axioms windowShellEstimates_from_ordinary
end KiwiLean.R404.Triangular
end
