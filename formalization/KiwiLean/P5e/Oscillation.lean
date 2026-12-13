import KiwiLean.P5e.TollCharge
import KiwiLean.P5e.TollTree

/-! Simultaneous linear bound on the sum of normalized projected
suprema along every lineage. The extra initial supremum telescopes
the designated-child term without any independence across scales. -/
namespace KiwiLean.P5e.Pieces
open MeasureTheory ProbabilityTheory KiwiLean.P5d Real Filter
noncomputable section

variable {N d : ℕ} (A : VectorD d →L[ℝ] Plane)

def bill (hn : 0 < N) : (ℕ → Fin N) → WalkPath d → ℕ → ℕ
  | _, f, 0 => ⌈2*mag A f⌉₊
  | u, f, n+1 => charge A hn (u 0) f +
      bill hn (fun j ↦ u (j+1)) (segment hn (u 0) f) n

def totalMag (hn : 0 < N) : (ℕ → Fin N) → WalkPath d → ℕ → ℝ
  | _, f, 0 => mag A f
  | u, f, n+1 => mag A f + totalMag hn (fun j ↦ u (j+1)) (segment hn (u 0) f) n

theorem bill_pays (hn : 0 < N) (u : ℕ → Fin N) (f : WalkPath d) (n : ℕ) :
    mag A f + totalMag A hn u f n ≤ (bill A hn u f n:ℝ) := by
  induction n generalizing f u with
  | zero =>
    rw [totalMag,bill,← two_mul]
    exact Nat.le_ceil _
  | succ n ih =>
    rw [bill,totalMag,Nat.cast_add,charge]
    linarith only [ih (fun j ↦ u (j+1)) (segment hn (u 0) f),
      Nat.le_ceil (2*mag A f - mag A (segment hn (u 0) f))]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem bill_large (H : BrownianMesh X μ B) (hn : 0 < N) (hs : 4 ≤ N)
    (u : ℕ → Fin N) (f : WalkPath d) (hf : f 0 = 0) {n k : ℕ}
    (h : k ≤ bill A hn u f n) :
    f ∈ Split.large (childSplit H hn) (shell A) n k := by
  induction n generalizing u f k with
  | zero =>
    rw [bill] at h
    exact h.trans (Nat.ceil_mono (show 2*mag A f ≤ 8*mag A f by linarith [mag_nonneg A f]))
  | succ n ih =>
    let j := min k (charge A hn (u 0) f)
    have hj : j ≤ k := min_le_left _ _
    have hl : j ≤ charge A hn (u 0) f := min_le_right _ _
    rw [Split.large]
    refine Set.mem_iUnion.mpr ⟨u 0,Set.mem_iUnion₂.mpr
      ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),charge_forced A H hn hs _ f hf j hl,?_⟩⟩
    refine ih (fun i ↦ u (i+1)) (segment hn (u 0) f) ?_ ?_
    · change Real.sqrt N • (zoom hn f (u 0) 0 - zoom hn f (u 0) 0) = 0
      rw [sub_self,smul_zero]
    rw [bill] at h
    unfold j
    omega

theorem uniform_oscillation (H : BrownianMesh X μ B) (hn : 0 < N) (hs : 4 ≤ N)
    (he : (B : Measure (WalkPath d)).map (endpoint A) = planar 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ᵐ f ∂(B : Measure (WalkPath d)), ∀ᶠ n in atTop,
      ∀ u : ℕ → Fin N, totalMag A hn u f n ≤ K*(n:ℝ) := by
  obtain ⟨K,hK,hh⟩ := Split.eventual_small (childSplit H hn) (shell A)
    (show 0 ≤ 4*exp 2 by positivity) (exp_pos (-(1:ℝ)/16))
    (exp_lt_one_iff.mpr (by norm_num)) (shell_tail A (projected_law A H he))
  refine ⟨K,hK,?_⟩
  filter_upwards [H.start,hh] with f hf hw
  filter_upwards [hw] with n hl
  intro u
  have hc : bill A hn u f n < K*n := not_le.mp (fun h ↦ hl (bill_large A H hn hs u f hf h))
  have hd : (bill A hn u f n:ℝ) ≤ K*(n:ℝ) := by exact_mod_cast hc.le
  exact (le_add_of_nonneg_left (mag_nonneg A f)).trans ((bill_pays A hn u f n).trans hd)

#print axioms uniform_oscillation
end
end KiwiLean.P5e.Pieces