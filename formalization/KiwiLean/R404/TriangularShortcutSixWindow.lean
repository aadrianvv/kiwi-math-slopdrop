import KiwiLean.R404.TriangularOrdinaryBK
import KiwiLean.R404.TriangularMultipointLimitInputs

/-! R404: turn the usual finite positive-scale six-arm estimate into the
precise unit SHORTCUTS event, including floors/ceilings. No extra
probabilistic hypothesis is introduced by this change of scale. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

/-- External ordinary near-critical polychromatic six-arm bound, on
literal max-norm integer annuli up to the physical unit cutoff. -/
def MultipointShortcutSixPower {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam) : Prop :=
  ∀ j, ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧
    ∀ᶠ R : ℝ in atTop, ∀ (c : Site) (r t : ℕ), 0 < r → r < t → (t : ℝ) ≤ R →
      (siteLaw ((f j).p R)).real {ω | AnnularShortcutSixArms ω c r t} ≤
        C * (((r : ℝ)/(t : ℝ)))^(2+β)

theorem shortcutUnit_scales_eventually {δ η : ℝ} (hδ : 0 < δ)
    (hηδ : 256*δ ≤ η) (hη : η ≤ 1) :
    ∀ᶠ R : ℝ in atTop, 0 < (2*shortcutGridCells R δ+1) ∧
      2*shortcutGridCells R δ+1 < shortcutTestCells R η ∧ (shortcutTestCells R η : ℝ) ≤ R := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1/δ)] with R hR hRδ
  have hMesh : 1 ≤ R*δ := (div_le_iff₀ hδ).mp hRδ
  have hη₀ : 0 < η := by linarith only [hδ, hηδ]
  let s := shortcutGridCells R δ
  let t := shortcutTestCells R η
  have hScaledδ := mul_le_mul_of_nonneg_left hηδ hR.le
  have hLarge : 256 ≤ R*η := by nlinarith only [hScaledδ,hMesh]
  have hs₁ : (s : ℝ) < 2*R*δ+1 := Nat.ceil_lt_add_one (by positivity)
  have hs' : (s : ℝ) ≤ 3*(R*δ) := by linarith only [hs₁,hMesh]
  have ht₀ : (t : ℝ) ≤ R*η/16 := Nat.floor_le (by positivity)
  have ht₁ : R*η/16 < (t : ℝ)+1 := Nat.lt_floor_add_one _
  have ht' : R*η/32 ≤ (t : ℝ) := by linarith only [ht₁,hLarge]
  have hst : 2*s+1 < t := by
    exact_mod_cast (show (2 : ℝ)*(s : ℝ)+1 < (t : ℝ) by nlinarith only [hs',ht',hScaledδ,hLarge])
  refine ⟨by omega, hst, ht₀.trans ?_⟩
  have H := mul_le_mul_of_nonneg_left hη hR.le
  linarith only [H, hR]

theorem MultipointShortcutSixPower.shortcutUnitOrdinary {ι σ : Type*}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (hSix : MultipointShortcutSixPower f)
    (blocking : ∀ j, ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ a ∈ Ioc (0 : ℝ) 1,
      ∀ᶠ R : ℝ in atTop, ∀ c : Site,
        q ≤ (siteLaw ((f j).p R)).real (closedShortcutCircuit c (4*wideIntervalStep R a))) :
    ∀ j, ∃ q C β : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 ≤ C ∧ 0 < β ∧
      ShortcutUnitPublishedInputs (f j).p q C β := by
  intro j
  obtain ⟨q,hq,hq₁,hBlock⟩ := blocking j
  obtain ⟨C,β,hC,hβ,hSc⟩ := hSix j
  refine ⟨q,C,β,hq,hq₁,hC,hβ,ShortcutUnitPublishedInputs.of_blocking_six hBlock ?_⟩
  intro δ η hδ hηδ hη
  filter_upwards [hSc, shortcutUnit_scales_eventually hδ hηδ hη] with R hn ⟨hr,hrt,ht⟩ c
  exact hn c (2*shortcutGridCells R δ+1) (shortcutTestCells R η) hr hrt ht

#print axioms shortcutUnit_scales_eventually
#print axioms MultipointShortcutSixPower.shortcutUnitOrdinary

end KiwiLean.R404.Triangular
