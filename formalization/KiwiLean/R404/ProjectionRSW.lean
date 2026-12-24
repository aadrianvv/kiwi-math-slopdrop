import KiwiLean.R404.NarrowStep
import KiwiLean.R404.TiltedBound
import KiwiLean.R404.ProjectionGrid

/-! # From a projected span discrepancy to finite RSW

Take a mesh one quarter the size of the discrepancy. The successful
strip then has excess width at least one mesh spacing, so a fixed
number of overlapping copies reaches the target aspect ratio. -/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory Aspect Projection KiwiLean.R398.Arm

theorem fixed_minority_of_projection
    (rect : ∀ (p : Set.Icc (0:ℝ) 1) {n m C : ℕ}, 0 < m → 3 ≤ n → n ≤ C*m →
      ∀ {e : ℤ}, 4*(m:ℤ) ≤ e → ∀ {δ : ℝ}, 0 < δ →
        δ ≤ (siteLaw p).real (tilted (strictBox 0 0 n (20*n)) e) →
        ∃ h : ℕ, 3 ≤ h ∧ h ≤ n ∧ δ / (8 * ((64*C:ℕ) : ℝ)^3) ≤ coreProb p (h+m) h) :
    FixedMinorityStep := by
  obtain ⟨C,hC,δ,hδ,N,H⟩ := tilted_bound
  let D := 8*C
  let q := δ / (8 * ((64*D:ℕ) : ℝ)^3)
  have hq : 0 < q := by unfold q D; positivity
  refine ⟨q^(2*(2*D)+1),pow_pos hq _, max N (4*C), ?_⟩
  intro p hp n hn hn' window
  let m := n / (4*C)
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < 4*C)).mpr (by omega)
  have cap : n ≤ D*m := by
    have H₀ := (Nat.lt_mul_div_succ n (by omega : 0 < 4*C)).le
    exact (H₀.trans (Nat.mul_le_mul_left _ (by omega : m+1 ≤ 2*m))).trans_eq
      (by unfold D; ring)
  have align : 4*m ≤ n/C := by
    unfold m
    rw [mul_comm 4 C, ← Nat.div_div_eq_div_mul, mul_comm]
    exact Nat.div_mul_le_self _ _
  obtain ⟨h,hh,le,seed⟩ := rect p hm (by omega) cap (by exact_mod_cast align)
    hδ (H p hp n (by omega) (window n (by omega) le_rfl))
  have span : increment n ≤ h + (2*D + 1)*m := by
    rw [Nat.add_mul,one_mul,mul_assoc]
    unfold increment
    omega
  exact chain_to_increment p hh le span hq.le seed

/-- Uniform finite RSW for every Bernoulli parameter, including the
limit-one estimate on the exact board with uncoloured end sides. -/
theorem finite_bernoulli_rsw : FiniteBernoulliRSW :=
  fixed_minority_step_iff_finite_rsw.mp (fixed_minority_of_projection tilted_to_rectangle)

/-- The finite-size minority crossing tail now needs no RSW hypothesis. -/
theorem minority_rectangle_tail :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∀ ε : ℝ, ε ≤ e →
      PublishedMinorityRectangle ε (Real.exp 1) (1/2) := by
  obtain ⟨e,he,hu,H⟩ := one_scale_of_finite_rsw finite_bernoulli_rsw
  exact ⟨e,he,hu,fun ε h => tail_of_one_scale (by linarith) (H ε h)⟩

#print axioms finite_bernoulli_rsw
#print axioms minority_rectangle_tail

end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
