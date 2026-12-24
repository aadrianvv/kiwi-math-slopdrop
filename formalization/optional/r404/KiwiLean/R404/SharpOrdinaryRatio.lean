import KiwiLean.R404.SharpMultiArm
import KiwiLean.R404.TriangularOrdinaryArmRatio

/-!
# Multipoint limits without the ordinary arm-ratio hypothesis

The microscopic and trial estimates use the same critical prefactor.
Near-critical ordinary circuits and the macroscopic disk tests are
still inputs, in addition to the three- and four-arm power bounds.
-/

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

theorem annulusLower_from_multi {ι σ : Type*} {z : ι → PhysicalPlane}
    {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam} {b₀ K : ℝ}
    (hb₀ : 0 < b₀) (hK : 1 ≤ K) (multi : MultipointMultiPower f b₀ K) :
    ∃ bMax > 0, ∀ j (i : ι) (a b : ℝ), 0 < a → a < b → b < bMax →
      ∃ L > 0, ∀ᶠ R in atTop, L ≤ (siteLaw ((f j).p R)).real (locatedDiskArm R (z i) a b) := by
  obtain ⟨c,η,hc,hη,_,disk⟩ := criticalDiskPurity
  exact multi.annulusLower hb₀ hK hc hη disk

theorem multipoint_eq6_of_multi_circuit {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {Kcut b₀ K : ℝ} {q : ℝ≥0}
    (hb₀ : 0 < b₀) (hK₀ : 1 ≤ K)
    (hz0 : z o = 0) (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0 + b₀ < Kcut)
    (hq : 0 < q) (hq₁ : q < 1)
    (multi : MultipointMultiPower f b₀ K)
    (circ : MultipointCircuitBounds f b₀ q)
    (macroLimits : MultipointMacroDiskLimits f Kcut) :
    ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ =>
      R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw ((f j).p R)).real
        (euclideanJointCutoff R Kcut ((f j).points R))) atTop (𝓝 L) := by
  obtain ⟨c,η,hc,hη,_,disk⟩ := criticalDiskPurity
  obtain ⟨d,hd,Karm,hK,ordinary⟩ := multi.ordinary hb₀ hK₀ hc hη disk circ
  exact multipoint_eq6_of_multi f hd.1 hK₀ hz0
    (fun i j ne => lt_of_le_of_lt (by linarith only [hd.2]) (hSep ne))
    (fun i => lt_of_le_of_lt (by linarith only [hd.2]) (hFar i)) hq hq₁ hK
    (fun j b hb hbd => multi j b hb (by linarith only [hbd,hd.2])) ordinary macroLimits

end
end KiwiLean.R404.Triangular
