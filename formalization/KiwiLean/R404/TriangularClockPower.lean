import KiwiLean.R404.Dec24GPSPivotalWindowPower
import KiwiLean.R404.TriangularClockWindow
import KiwiLean.R404.TriangularMultipointFourPower

/-!
# Multipoint windows from the two comparisons at the origin

Uniformity in the paths uses only their common limiting parameter.
The radius is chosen first, and the threshold in R can depend on
the selected path and radius. This supplies the four-arm input to
the literal pivotal and circuit estimates.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

variable {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam b₀ E K : ℝ}



theorem four_from_comparisons {T : ℝ → Set Site} {C d b A δ B : ℝ}
    (disk : DiskInput T C d) (order : CriticalOrder b A) (stable : Stability δ B)
    (f : σ → NearCriticalMultipointPath z o lam) (hb₀ : 0 < b₀) :
    ∃ r ∈ Ioc (0:ℝ) b₀, ∃ K ≥ 1, MultipointFourPower f r K := by
  obtain ⟨E,he,K,hK,power⟩ := stable.window disk order
  obtain ⟨r,hr,h⟩ := power.multipoint he f hb₀
  exact ⟨r,hr,K,hK,h⟩

end
end KiwiLean.R404.Triangular.Clock
