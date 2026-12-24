import KiwiLean.R412.ChartTest

/-!
# R412: the joint perturbation bound of §7

This combines the constructed dyadic partitions, the explicit grid
denominator, the oriented forbidden-point charge, ordered private draws,
the repeated-point tuple moment and resampling. The remaining geometric
inputs are chart tests, observed local density and the diameter bound.
It is a finite probability guarantee, not a complexity theorem about
building the charts or evaluating the tests.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Perturbation
open Tuples PrivateGrid

def levels (n : ℕ) := Nat.clog 2 (2*n)
def partitionCount (b n : ℕ) := 4096*((b+1)^2 * levels n)
def gridSize (n : ℕ) := 2^Nat.clog 2 (4*n^2)

theorem levels_bound (n : ℕ) : n ≤ 2^levels n :=
  le_trans (show n ≤ 2*n by omega) (Nat.le_pow_clog (by decide) _)

theorem grid_bound (n : ℕ) : n ≤ gridSize n := by
  apply le_trans _ (Nat.le_pow_clog (by decide) (4*n^2))
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]

variable {X G A : Type*} [Fintype X] [Nonempty X] {D : PseudoMetricSpace X}

theorem advertised_series (D : PseudoMetricSpace X) (b : ℕ) :
    Nonempty (Series D (levels (Fintype.card X)) (partitionCount b (Fintype.card X))) := by
  have hn := Fintype.card_pos (α := X)
  have hk : 1 ≤ levels (Fintype.card X) := Nat.clog_pos (by decide) (by omega)
  have hm : levels (Fintype.card X) ≤ (b+1)^2 * levels (Fintype.card X) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  exact series_exists D _ (hk.trans hm)
    ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) hm))

variable [Fintype G] [Nonempty G] [Fintype A]

abbrev Grid (X G : Type*) [Fintype X] (b : ℕ) :=
  Slots X G (levels (Fintype.card X)) (partitionCount b (Fintype.card X)) →
    Fin (gridSize (Fintype.card X))

/-- The probability and expected-draw bounds for the same random grid
across the entire finite list of tests. -/
theorem joint_grid (b : ℕ) (hb : 1 ≤ b) (P : Series D (levels (Fintype.card X))
    (partitionCount b (Fintype.card X))) (aux : Finset X) {T₀ B : ℝ} (hT : 0 ≤ T₀)
    (w : A → X → ℝ) (R : A → Grid X G b → X → X → Prop) (r : A → ℝ)
    (hB : 0 < B) (hr : ∀ i, 1 ≤ r i)
    (hw : ∀ i x, 0 ≤ w i x) (hw' : ∀ i x, w i x ≤ B)
    (hrel : ∀ i, Clustered (R i)) (ht : ∀ i, ChartTest P aux b T₀ (r i) (R i))
    (hball : ∀ i, BallBound (w i) (pdist D) (r i) B)
    (hd : ∀ x y, pdist D x y ≤ Fintype.card X) :
    let K := (partitionCount b (Fintype.card X):ℝ)*separationFactor b T₀
    let W := 4 * budget K B (levels (Fintype.card X)) (Fintype.card A) (Fintype.card X) aux.card
    2 * mass (overload w R W) ≤ Fintype.card (Grid X G b) ∧
    ∃ T : ℝ, HasSum (rejectPrefix (overload w R W)) T ∧ T ≤ 2 := by
  intro K W
  have hn := Fintype.card_pos (α := X)
  have hm := hn.trans_le (grid_bound _)
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hk : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast P.pos) (separationFactor_one hb' hT)
  have hl (x y : X) : pdist D x y ≤ 2^levels (Fintype.card X) :=
    (hd x y).trans (by exact_mod_cast levels_bound _)
  have hg (i : A) (x y : X) :
      pdist D x y ≤ 24*K*gridSize (Fintype.card X)*r i := by
    have hu : (Fintype.card X:ℝ) ≤ gridSize (Fintype.card X) := by exact_mod_cast grid_bound _
    have h₁ : 1 ≤ 24*K := by linarith
    have h₂ : (0:ℝ) ≤ gridSize (Fintype.card X) := by positivity
    exact (hd x y).trans (hu.trans ((le_mul_of_one_le_left h₂ h₁).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) h₂) (hr i))))
  have : NeZero (partitionCount b (Fintype.card X)) := ⟨P.pos.ne'⟩
  have : NeZero (gridSize (Fintype.card X)) := ⟨hm.ne'⟩
  have hgood : 2 * mass (overload w R W) ≤ Fintype.card (Grid X G b) :=
    weighted_bins hm (pdist D) aux w R r (zero_le_one.trans hk) hB
      (fun i => zero_lt_one.trans_le (hr i)) hw hw' hrel
      (fun i => (ht i).certifies hm hb' hT (hr i) hl) hg hball _
      (fun i x y => (hl x y).trans (le_mul_of_one_le_right (by positivity) (hr i)))
  exact ⟨hgood,expected_draws _ hgood⟩

end KiwiLean.R412.Perturbation
