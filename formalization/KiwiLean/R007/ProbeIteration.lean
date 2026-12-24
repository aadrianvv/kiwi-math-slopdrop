import KiwiLean.R007.ProbeTest

/-! # Simultaneous sparse tests for every conjugate-dominated partition

At each stage the next sign test contracts the surviving count by
23/24 up to an additive error. We track discarded valid partitions
separately so these errors only accumulate linearly.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT
open scoped Classical

def reach (J m : ℕ) := (J^3+1)^(2*m) - 1
theorem reach_succ (J m : ℕ) : reach J (m+1) + 1 = (reach J m+1)*(J^3+1)^2 := by
  unfold reach
  rw [Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by omega)),
    Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by omega)),mul_add,mul_one,pow_add]


namespace Probe
variable {Ω : Type} [Fintype Ω] {d : ℕ} (I : Fin d → ℕ) (X : Ω → Fin d → ℝ)
structure Controlled (n : ℕ) (C N : ℝ) : Prop where
  size : (Fintype.card Ω : ℝ) = N
  positive : 0 < N
  upper : ∀ (w : ℕ → ℝ),
    (∑ u, ∑ i, steps I X u w i ^ 2) ≤
      (∑ i : Fin n.sqrt, w i.val^2) * (2 * (layerSum * (C * N * temperature n ^ 2)))
  weak : ∀ {L : ℝ} {J D K R : ℕ},
    0 < J → 0 < K → D+K ≤ R → D+K ≤ n.sqrt →
    ((2*(D+K)+1+(D+K+1)*J:ℕ):ℝ) ≤ temperature n →
    4*(J:ℝ)^2*L^2 = K * temperature n^2 →
    (J:ℝ) * (∑ u, yes (underpowered I X (windowW D (D+K) R) L u)) ≤ 3 * (C * exp 2 * N)
variable {I X} {N : ℝ}
private theorem lost_count {C L : ℝ} {n J D K R : ℕ} (hc : 0 < C) (h : Controlled I X n C N)
    (hj : 0 < J) (hk : K = (D+1)*J^3) (hr : 0 < R) (hd : (D+K)^2 ≤ (D+1)*R)
    (survives : Test Ω d) (hs : ∀ u b, survives u b → 0 ≤ bitSum (steps I X u (cutW (D+K))) b)
    (hl : 0 < L) (he : 4*(J:ℝ)^2*L^2 = K * temperature n^2) :
    (J:ℝ) * testCount (fun u b => survives u b ∧ ¬passes I X (windowW D (D+K) R) L u b) ≤
      16 * layerSum * C * totalCount N d := by
  let w (i : ℕ) := cutW (D+K) i - windowW D (D+K) R i
  have hp := h.positive
  have h0 := layerSum_nonneg
  have hu := (h.upper w).trans (mul_le_mul_of_nonneg_right
    (outside_sq (D+K) D R n.sqrt hr hd) (by positivity))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left ((missed_sq I X hl hs).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))) (Nat.cast_nonneg J)).trans
  rw [hk] at he
  push_cast at he
  have hj' : (0:ℝ) < J := by positivity
  have ht : 4*L^2 = (D+1:ℝ)*J*temperature n^2 := by
    apply mul_left_cancel₀ (sq_pos_of_pos hj').ne'
    linear_combination he
  unfold totalCount
  exact le_of_eq (by linear_combination -4 * layerSum * C * N * (2:ℝ)^d * ht)

theorem testCount_true (hc : (Fintype.card Ω : ℝ) = N) :
    testCount (d:=d) (fun (_ : Ω) _ => True) = totalCount N d := by
  simp [testCount,yes,totalCount,Bits,hc]

private theorem discard (survives E F : Test Ω d) :
    testCount (fun u b => survives u b ∧ ¬(E u b ∧ F u b)) ≤
      testCount (fun u b => survives u b ∧ ¬E u b) +
      testCount (fun u b => survives u b ∧ ¬F u b) := by
  unfold testCount
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  by_cases h : E u b
  · rw [yes_false (show ¬(survives u b ∧ ¬E u b) from fun g => g.2 h),zero_add]
    exact yes_mono (fun g => ⟨g.1,fun k => g.2 ⟨h,k⟩⟩)
  exact (yes_mono (fun g => ⟨g.1,h⟩)).trans (le_add_of_nonneg_right (yes_nonneg _))

theorem window_tests {C : ℝ} {n J : ℕ} (hc : 0 < C) (h : Controlled I X n C N) (hj : 0 < J)
    (m : ℕ) (hd : reach J m ≤ n.sqrt)
    (ht : ((2*reach J m+1+(reach J m+1)*J:ℕ):ℝ) ≤ temperature n) :
    ∀ (survives : Test Ω d), (∀ k ≤ reach J m, ∀ u b, survives u b → 0 ≤ bitSum (steps I X u (cutW k)) b) →
    ∃ E : Test Ω d, (∀ u, Reads I (reach J m) (E u)) ∧
      (J:ℝ) * testCount E ≤ (J*(23/24:ℝ)^m + m*(3*C*exp 2)) * totalCount N d ∧
      (J:ℝ) * testCount (fun u b => survives u b ∧ ¬E u b) ≤
        m*(16*layerSum*C)*totalCount N d := by
  induction m with
  | zero =>
    intro survives _
    refine ⟨fun _ _ => True,fun _ _ _ _ => Iff.rfl,?_,?_⟩
    · simp [testCount_true h.size]
    simp [testCount,yes]
  | succ m ih =>
    intro survives HS
    let D := reach J m
    let R := reach J (m+1)
    let K := (D+1)*J^3
    have hk : 0 < K := by unfold K; positivity
    have hr : R+1 = (D+1)*(J^3+1)^2 := reach_succ J m
    have hr' : R+1 = (D+K+1)*(J^3+1) := by rw [hr]; unfold K; ring
    have h1 : D+K ≤ R := by nlinarith only [hr',Nat.zero_le ((D+K+1)*J^3)]
    have h2 : (D+K)^2 ≤ (D+1)*R := by
      have hh : (D+K+1)^2 = (D+1)*(R+1) := by
        rw [hr]; unfold K; ring
      nlinarith
    have hd' : D+K ≤ n.sqrt := h1.trans hd
    have aux (a : ℕ) (ha : a ≤ R) : ((2*a+1+(a+1)*J:ℕ):ℝ) ≤ temperature n := by
      apply le_trans _ ht
      apply Nat.cast_le.mpr
      exact Nat.add_le_add (by change a ≤ reach J (m+1) at ha; omega)
        (Nat.mul_le_mul_right J (Nat.succ_le_succ ha))
    obtain ⟨E,hE,hp,hm⟩ := ih (by change D ≤ _; omega) (aux D (by omega)) survives
      (fun k hk => HS k (hk.trans (show D ≤ R by omega)))
    let L := √((K:ℝ)*temperature n^2/(4*(J:ℝ)^2))
    have ht' := temperature_pos n
    have hl : 0 < L := by unfold L; positivity
    have he : 4*(J:ℝ)^2*L^2 = K * temperature n^2 := by
      unfold L
      rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
    let w := windowW D (D+K) R
    let F : Test Ω d := passes I X w L
    refine ⟨fun u b => E u b ∧ F u b,?_,?_,?_⟩
    · intro u b c H
      exact and_congr (hE u b c (fun i hi => H i (lt_of_lt_of_le hi (show D ≤ R by omega))))
        (reads_passes I X u b c H)
    · have hweak := h.weak hj hk h1 hd' (aux _ h1) he
      have htc := test_contraction I X (k:=D+K) (R:=R) hl hE
      have htotal : 0 < totalCount N d := mul_pos h.positive (by positivity)
      have hcost : 0 ≤ (m:ℝ)*(3*C*exp 2)*totalCount N d := by positivity
      rw [pow_succ,Nat.cast_succ]
      change (J:ℝ) * testCount (fun u b => E u b ∧ passes I X (windowW D (D+K) R) L u b) ≤ _
      unfold totalCount at *
      linear_combination (J:ℝ) * htc + 23/24 * hp + (2:ℝ)^d * hweak + hcost / 24
    · have hmiss := lost_count hc h hj (show K=(D+1)*J^3 from rfl) (by omega : 0 < R) h2 survives (HS _ h1) hl he
      apply (mul_le_mul_of_nonneg_left (discard survives E F) (Nat.cast_nonneg J)).trans
      rw [mul_add,Nat.cast_succ]
      apply (add_le_add hm hmiss).trans_eq
      ring

#print axioms window_tests
end Probe
end KiwiLean.R007.Switch
