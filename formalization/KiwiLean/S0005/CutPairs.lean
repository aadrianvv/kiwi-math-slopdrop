import KiwiLean.S0005.CutPile

/-! S0005. Two candidate times. Retain the outer scales of one and
the inner scales of both. The discarded scales cost a fixed factor. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

namespace Plan
variable (P : Plan)
variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s t : ℝ} {k n : ℕ}

omit [IsProbabilityMeasure μ] in
theorem q_pos (g : 1 < P.q μ W * P.B) : 0 < P.q μ W :=
  pos_of_mul_pos_left (zero_lt_one.trans g) (Nat.cast_nonneg _)

private theorem inner_joint (h : Brownian μ W) (hs : s ∈ central) (ht : t ∈ central)
    (lo : P.R (k+1) < |s-t|) (n : ℕ) :
    μ.real (P.pile W s (k+2) n ∩ P.pile W t (k+2) n) =
      P.q μ W ^ (2*(n-(k+2))) := by
  have H := P.R_small (k+1)
  have V := P.R_pos (k+2)
  have I : Indep (window W (s-P.R (k+2)) (s+P.R (k+2)))
      (window W (t-P.R (k+2)) (t+P.R (k+2))) μ := by
    rcases lt_abs.mp lo with h'|h'
    · exact (win_indep h (P.before ht _) (by linarith) (P.before hs _)
        (by linarith) (P.after hs _)).symm
    · exact win_indep h (P.before hs _) (by linarith) (P.before ht _)
        (by linarith) (P.after ht _)
  rw [real_indep I (P.pile_inner ..) (P.pile_inner ..),P.pile_mass h hs,P.pile_mass h ht,
    two_mul,pow_add]

private theorem both_joint (h : Brownian μ W) (hs : s ∈ central) (ht : t ∈ central)
    (lo : P.R (k+1) < |s-t|) (hi : |s-t| ≤ P.R k) (hk : k ≤ n) :
    μ.real (P.pile W s 0 n ∩ P.pile W t 0 n) ≤
      P.q μ W ^ (k-1 + 2*(n-(k+2))) := by
  let A := P.pile W s (k+2) n ∩ P.pile W t (k+2) n
  cases k with
  | zero =>
    rw [Nat.zero_sub,Nat.zero_add,←P.inner_joint h hs ht lo n]
    exact measureReal_mono (inter_subset_inter (P.pile_mono W s (Nat.zero_le _) le_rfl)
      (P.pile_mono W t (Nat.zero_le _) le_rfl))
  | succ k =>
    have H := P.R_small k
    have V := P.R_pos (k+1)
    have U : P.R (k+1+2) ≤ P.R (k+1) := P.R_anti.antitone (by omega)
    rw [abs_le] at hi
    have M : MeasurableSet[window W (s-P.R k) (s+P.R k)] A :=
      (win_mono W (Icc_subset_Icc (by linarith) (by linarith)) _ (P.pile_inner W s (k+1+2) n)).inter
        (win_mono W (Icc_subset_Icc (by linarith) (by linarith)) _ (P.pile_inner W t (k+1+2) n))
    have L : μ.real (P.pile W s 0 n ∩ P.pile W t 0 n) ≤
        μ.real (P.pile W s 0 k ∩ A) := by
      refine measureReal_mono ?_
      exact fun _ hw => ⟨P.pile_mono W s le_rfl (by omega) hw.1,
        P.pile_mono W s (Nat.zero_le _) le_rfl hw.1,P.pile_mono W t (Nat.zero_le _) le_rfl hw.2⟩
    refine L.trans_eq ?_
    have e : μ.real (P.pile W s 0 k ∩ A) = μ.real (P.pile W s 0 k) * μ.real A := by
      rcases k.eq_zero_or_pos with rfl|hk'
      · have e : P.pile W s 0 0 = univ := by ext; simp [pile]
        simp [e]
      have r := P.R_anti hk'
      have p := P.R_pos k
      have I := win_sides h (P.before hs 0) (show s-P.R 0 ≤ s-P.R k by linarith)
        (show s-P.R k < s+P.R k by linarith) (show s+P.R k < s+P.R 0 by linarith) (P.after hs 0)
      exact real_indep I (P.pile_win W s 0 k) M
    rw [e,P.pile_mass h hs,show μ.real A = _ from P.inner_joint h hs ht lo n,
      ←pow_add,Nat.sub_zero,Nat.add_sub_cancel]

theorem pair_bound (h : Brownian μ W) (g : 1 < P.q μ W * P.B) (hs : s ∈ central)
    (ht : t ∈ central) (lo : k = n ∨ P.R (k+1) < |s-t|) (hi : |s-t| ≤ P.R k) (hk : k ≤ n) :
    μ.real (P.pile W s 0 n ∩ P.pile W t 0 n) ≤
      (P.q μ W ^ n)^2 / (P.q μ W ^ (k+5)) := by
  have r := P.q_pos g
  rw [le_div_iff₀ (by positivity),←pow_mul]
  have C := P.q_le h
  rcases lo with rfl|lo
  · have L : μ.real (P.pile W s 0 k ∩ P.pile W t 0 k) ≤ P.q μ W ^ k :=
      (measureReal_mono inter_subset_left).trans_eq (by rw [P.pile_mass h hs,Nat.sub_zero])
    refine (mul_le_mul_of_nonneg_right L (by positivity)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_of_le_one r.le C (by omega)
  refine (mul_le_mul_of_nonneg_right (P.both_joint h hs ht lo hi hk) (by positivity)).trans ?_
  rw [←pow_add]
  exact pow_le_pow_of_le_one r.le C (by omega)

end Plan
#print axioms Plan.pair_bound
end KiwiLean.S0005.Cut
