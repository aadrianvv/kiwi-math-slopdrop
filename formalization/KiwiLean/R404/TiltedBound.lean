import KiwiLean.R404.LargeWalkBarrier
import KiwiLean.R404.ProjectionCrossing
import KiwiLean.R404.Dec24NolinBlockDoubling

/-! # A macroscopic discrepancy between two projected spans

Choose the number of large excursions before fixing the second mesh.
Only then do we choose how many small excursions to exclude. This keeps
both BK losses below a quarter of the given easy-crossing threshold. -/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection
open Set MeasureTheory KiwiLean.R398.Arm

private theorem floor_scale {n D : ℕ} (hD : 0 < D) (hn : D ≤ n) :
    (n:ℤ) ≤ ((2*D:ℕ):ℤ) * ((n/D:ℕ):ℤ) := by
  have pos : 1 ≤ n/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa)
  have h : n < (n/D+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  have h' := h.le.trans (Nat.mul_le_mul_right D (show n/D+1 ≤ 2*(n/D) by omega))
  rw [mul_right_comm] at h'
  exact_mod_cast h'

private theorem suppress (D : ℕ) (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∃ N : ℕ, ∀ p : Set.Icc (0:ℝ) 1, p ≤ critical →
      ∀ n : ℕ, N ≤ n →
        (siteLaw p).real (largeWalk (strictBox 0 0 n (20*n)) (↑(n / D) : ℤ)) ^ M ≤ ε := by
  obtain ⟨q,hq,hq',N,H⟩ := largeWalk_bound (2*D)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hε hq'
  refine ⟨m+1,by omega,max N D,?_⟩
  intro p hp n hn
  have L := H p hp n (by omega) _ (floor_scale hD (by omega))
  refine (pow_le_pow_left₀ measureReal_nonneg L _).trans ?_
  rw [pow_succ]
  exact (mul_le_of_le_one_right (pow_nonneg hq m) hq'.le).trans hm.le

theorem tilted_bound :
    ∃ C : ℕ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ p : Set.Icc (0:ℝ) 1, p ≤ critical →
      ∀ n : ℕ, N ≤ n → Real.exp (-1) / 14400 ≤ prob p n →
        δ ≤ (siteLaw p).real (tilted (strictBox 0 0 n (20*n)) (↑(n / C) : ℤ)) := by
  let t := Real.exp (-1) / 14400
  have ht : 0 < t/4 := by unfold t; positivity
  obtain ⟨M,hM,N₁,H₁⟩ := suppress 4 (by decide) ht
  let D := 4 * (16*M)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨K,hK,N₂,H₂⟩ := suppress D hD ht
  let C := D * (3*K)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,t/2,by linarith,max 8 (max C (max N₁ N₂)),?_⟩
  intro p hp n hn h
  have E : 1 ≤ n/C := (Nat.le_div_iff_mul_le hC).mpr (by omega)
  have coarse : M*(16*(n/D)) ≤ n/4 := by
    unfold D
    rw [← Nat.div_div_eq_div_mul, ← mul_assoc, mul_comm M, mul_comm]
    exact Nat.div_mul_le_self _ _
  have fine : K*(3*(n/C)) ≤ n/D := by
    unfold C
    rw [← Nat.div_div_eq_div_mul, ← mul_assoc, mul_comm K, mul_comm]
    exact Nat.div_mul_le_self _ _
  have small := (Nat.le_mul_of_pos_left _ hK).trans fine
  have big := (Nat.le_mul_of_pos_left _ hM).trans coarse
  have B := projection_bound p (n := n) (h := 20*n) (M := M) (K := K)
    (R := ↑(n/4)) (r := ↑(n/D)) (e := ↑(n/C))
    (by omega) (by omega) (by exact_mod_cast big) (by exact_mod_cast fine)
    (by exact_mod_cast coarse) (by omega)
  change t ≤ (siteLaw p).real (core 0 0 n (20*n)) at h
  linarith only [B,h,H₁ p hp n (by omega),H₂ p hp n (by omega)]

#print axioms tilted_bound
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection
