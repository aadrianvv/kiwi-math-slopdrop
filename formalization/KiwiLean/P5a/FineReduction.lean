module

public import KiwiLean.P5a.FineLevels
public import KiwiLean.P5a.ClockCoarse

/-! Apply the corrected potential inequality to the density tree of an
actual maximizing schedule. The interval comparison handles the initial
levels and the final bound is uniform over schedules. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Real Finset
open scoped BigOperators

structure FineControl (D : ClockTree) (ρ B : ℝ) (s d : ℕ) where
  correction : ClockTree
  comparison : ClockTree
  first : (𝔼 p, |correction s p|) ≤ ρ / 32
  last : (𝔼 p, |correction d p|) ≤ ρ / 32
  error : ∀ m ∈ Ico s d, ∀ p,
    |treeComparison D correction m p - comparison m p| ≤ B
  cost : ∀ m ∈ Ico s d, (𝔼 p, clockWeight ρ (D m p) * comparison m p) ≤
    B * ρ ^ (1 / 3 : ℝ) * √(codingFactor (ρ ^ (1 / 3 : ℝ)) (levelLoss ρ D) m)
  weights : ∀ m ∈ Ico s d, weightChange ρ D correction m ≤
    levelLoss ρ D (m + 1) / 2 + B * ρ ^ (1 / 3 : ℝ)

noncomputable def upperConstant (M C B : ℝ) : ℝ :=
  max 1 (max (64*M + 64*(4*C)*4 + 1024*(4*C)^2*4)
    ((8 * (128 * (4 * B) ^ 2 + 1) * 2) ^ (3 / 2 : ℝ)))

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {r : ℤ} {d n : ℕ} {C M B L ρ : ℝ}

theorem occupation_of_fine (hK : ∀ x, 0 ≤ K x) (hM : 0 ≤ M)
    (hMass : ∀ x : ℝ, ∀ I : Finset ℤ, ∑ i ∈ I, K (x - i) ≤ M)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hd : (d : ℝ) ≤ 2*L) (hs : start L ≤ d) (hn : n ≤ (2^d)^2)
    {z : ℕ → ℤ} (hz : IsSchedule r (2^d) z)
    (hmax : occupation K S n r (2^d) = scheduleScore K S n z)
    (hρ : occupation K S n r (2^d) / (2 : ℝ)^d ≤ ρ)
    (hρ' : ρ/2 ≤ occupation K S n r (2^d) / (2 : ℝ)^d)
    (he : ∀ m < start L, CoarseComparison K S z n r d m C L)
    (hf : L^(3/2:ℝ) ≤ ρ → Nonempty (FineControl (density K S z n r d) ρ B (start L) d)) :
    occupation K S n r (2^d) / (2 : ℝ)^d ≤ upperConstant M C B * L^(3/2:ℝ) := by
  have hl := zero_le_one.trans hL
  have hu := one_le_rpow hL (by norm_num : (0:ℝ) ≤ 3/2)
  refine hρ.trans ?_
  unfold upperConstant
  by_cases hr : L ^ (3/2:ℝ) ≤ ρ
  · have hp := hu.trans hr
    have hstart := coarse_mean_bound hK hC hl hz hρ hs he
    have root : (𝔼 p, density K S z n r d 0 p) ≤ M := by
      refine (density_root hMass hz).trans ?_
      rw [div_le_iff₀ (by positivity), mul_comm M]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hM
    by_cases h : ρ/32 ≤ (𝔼 p, density K S z n r d (start L) p)
    · apply (coarse_absorb (zero_le_one.trans hp) hL hM (show 0 ≤ 4*C by positivity)
        (h.trans (hstart.trans (add_le_add_left root _)))).trans
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    obtain ⟨f⟩ := hf hr
    apply le_trans _ (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
    have hend : ρ / 2 ≤ 𝔼 p, density K S z n r d d p := by
      rw [density_last hz, ← hmax]
      exact hρ'
    exact upper_of_tree hp hB (by norm_num) hl hs
      ((Nat.cast_le.mpr (Nat.sub_le d _)).trans hd) (density_nonneg hK)
      (fun m => (density_mean_le hK hz m).trans hρ) (not_le.mp h).le hend
      f.first f.last f.error f.cost f.weights
  · exact (not_le.mp hr).le.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))

end KiwiLean.P5a.ClockGrid
