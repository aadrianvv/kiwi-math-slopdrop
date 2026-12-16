import KiwiLean.R404.SharpOrdinaryRatio
import KiwiLean.R404.TriangularMultipointFourPower

/-!
# Sharp microscopic normalization from the four-arm box test

A common perturbation radius works in both colors. The endpoint
uses only a four-arm box upper bound for the microscopic estimate.
The circuit and macro assumptions enter the multipoint limit only.
-/

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

variable {ι σ : Type*} {z : ι → PhysicalPlane}
  {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam} {b₀ K : ℝ}

theorem MultipointFourPower.both_colors (four : MultipointFourPower f b₀ K)
    (hb₀ : 0 < b₀) (hK : 1 ≤ K) :
    ∃ d ∈ Ioc (0:ℝ) b₀, ∃ H ≥ 1, MultipointMultiPower f d H ∧ ReflectedMultiPower f d H := by
  obtain ⟨c,η,hc,hη,_,disk⟩ := criticalDiskPurity
  exact four.both hb₀ hK hc hη disk

theorem microscopicArm_from_four (hb₀ : 0 < b₀) (hK : 1 ≤ K)
    (four : MultipointFourPower f b₀ K) :
    ∃ d ∈ Ioc (0:ℝ) b₀, ∃ c η A C : ℝ, 0 < c ∧ 0 < η ∧ 0 < A ∧ 0 < C ∧
      DiskPrefactor c η ∧ CenteredMicroscopicArmBound f d c A ∧
      LocatedMicroscopicArmBound f d c C := by
  obtain ⟨u,hu,H,hH,multi,_⟩ := four.both_colors hb₀ hK
  obtain ⟨d,hd,data⟩ := microscopicArm_from_multi hu.1 hH multi
  exact ⟨d,⟨hd.1,hd.2.trans hu.2⟩,data⟩

theorem annulusLower_from_four (hb₀ : 0 < b₀) (hK : 1 ≤ K)
    (four : MultipointFourPower f b₀ K) :
    ∃ bMax > 0, ∀ j (i : ι) (a b : ℝ), 0 < a → a < b → b < bMax →
      ∃ L > 0, ∀ᶠ R in atTop, L ≤ (siteLaw ((f j).p R)).real (locatedDiskArm R (z i) a b) := by
  obtain ⟨u,hu,H,hH,multi,_⟩ := four.both_colors hb₀ hK
  exact annulusLower_from_multi hu.1 hH multi

theorem multipoint_eq6_of_four_circuit [Fintype ι] [Nontrivial ι] [Nonempty σ]
    (f : σ → NearCriticalMultipointPath z o lam) {Kcut : ℝ} {q : ℝ≥0}
    (hb₀ : 0 < b₀) (hK₀ : 1 ≤ K)
    (hz0 : z o = 0) (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0 + b₀ < Kcut)
    (hq : 0 < q) (hq₁ : q < 1)
    (four : MultipointFourPower f b₀ K)
    (circ : MultipointCircuitBounds f b₀ q)
    (macroLimits : MultipointMacroDiskLimits f Kcut) :
    ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ =>
      R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw ((f j).p R)).real
        (euclideanJointCutoff R Kcut ((f j).points R))) atTop (𝓝 L) := by
  obtain ⟨d,hd,H,hH,multi,_⟩ := four.both_colors hb₀ hK₀
  exact multipoint_eq6_of_multi_circuit f hd.1 hH hz0
    (fun i j ne => lt_of_le_of_lt (by linarith only [hd.2]) (hSep ne))
    (fun i => lt_of_le_of_lt (by linarith only [hd.2]) (hFar i)) hq hq₁ multi
    (fun j b hb hbd => circ j b hb (hbd.trans_le hd.2)) macroLimits

end
end KiwiLean.R404.Triangular
