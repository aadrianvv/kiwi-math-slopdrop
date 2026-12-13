module
public import KiwiLean.P16a.GlobalSubcriticalRound

/-! A diagonal argument converting sequential intermediate-range bounds
to uniform bounds between fixed multiples of the endpoint scales. -/

@[expose] public section
namespace KiwiLean.P16a.Subcritical
open Filter Real Asymptotics Topology
open scoped Nat.Prime

def Fit (D : ℝ) (n t : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ n ∧ D*J n ≤ U n t ∧ D*U n t ≤ W n

private theorem sequence_limits {t : ℕ → ℕ}
    (ht : ∀ D : ℝ, 0 < D → ∀ᶠ n in atTop, Fit D n (t n)) :
    (∀ᶠ n in atTop, 1 ≤ t n ∧ t n ≤ n) ∧
    J =o[atTop] (fun n => U n (t n)) ∧ (fun n => U n (t n)) =o[atTop] W := by
  refine ⟨(ht 1 zero_lt_one).mono fun n hn => ⟨hn.1,hn.2.1⟩,?_⟩
  have hh (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ n in atTop, ‖J n‖ ≤ δ*‖U n (t n)‖ ∧ ‖U n (t n)‖ ≤ δ*‖W n‖ := by
    filter_upwards [ht (1/δ) (by positivity), hJ.eventually_ge_atTop 0] with n hn hj
    obtain ⟨ht,ht',hu,hw⟩ := hn
    have hu' : 0 ≤ U n (t n) := le_trans (by positivity) hu
    rw [one_div, inv_mul_le_iff₀ hd] at hu hw
    simp only [Real.norm_eq_abs,abs_of_nonneg hj,abs_of_nonneg hu',
      abs_of_nonneg (show 0 ≤ W n from sqrt_nonneg _)]
    exact ⟨hu,hw⟩
  exact ⟨isLittleO_iff.mpr fun δ hd => (hh δ hd).mono fun _ h => h.1,
    isLittleO_iff.mpr fun δ hd => (hh δ hd).mono fun _ h => h.2⟩

/-- If no fixed D works, choose one counterexample for each D and fill
the other indices by a sequence with deficit asymptotic to √L. A natural
number selected more than once can use any of its labels, since the
finitely many small labels affect just finitely many indices. -/
theorem lift_dense {P : ℕ → ℕ → Prop}
    (hp : ∀ t : ℕ → ℕ, (∀ᶠ n in atTop, 1 ≤ t n ∧ t n ≤ n) →
      J =o[atTop] (fun n => U n (t n)) →
      (fun n => U n (t n)) =o[atTop] W → ∀ᶠ n in atTop, P n (t n)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ t, Fit D n t → P n t := by
  classical
  by_contra h
  have hex (k : ℕ) : ∃ n : ℕ, ∃ t : ℕ, k ≤ n ∧ Fit (k+1:ℝ) n t ∧ ¬ P n t := by
    by_contra! h'
    exact h ⟨k+1,by positivity,eventually_atTop.mpr ⟨k,fun n hn t ht => h' n t hn ht⟩⟩
  choose m u hm hfit hbad using hex
  let t (n : ℕ) := if h : ∃ k, m k = n then u h.choose else rounded n √(log n)
  have ht (D : ℝ) (hd : 0 < D) : ∀ᶠ n in atTop, Fit D n (t n) := by
    obtain ⟨K,hK⟩ := exists_nat_gt D
    have hlarge : ∀ᶠ n in atTop, ∀ k ∈ Set.Iio K, m k < n :=
      (eventually_all_finite (Set.finite_Iio K)).mpr fun k _ => eventually_gt_atTop (m k)
    filter_upwards [filler D hd,hlarge,hJ.eventually_ge_atTop 0] with n hf hl hj
    unfold t
    split
    · rename_i h
      have hk : K ≤ h.choose :=
        le_of_not_gt fun hlt => (hl _ hlt).ne h.choose_spec
      have hk' : D ≤ (h.choose:ℝ)+1 :=
        (hK.le.trans (Nat.cast_le.mpr hk)).trans (by linarith)
      have hs := hfit h.choose
      rw [h.choose_spec] at hs
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hs
      have hu : 0 ≤ U n (u h.choose) := le_trans (by positivity) h₃
      exact ⟨h₁,h₂,(mul_le_mul_of_nonneg_right hk' hj).trans h₃,
        (mul_le_mul_of_nonneg_right hk' hu).trans h₄⟩
    · exact hf
  obtain ⟨h₁,h₂,h₃⟩ := sequence_limits ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp t h₁ h₂ h₃)
  have hn := hN _ (hm N)
  have he : ∃ k, m k = m N := ⟨N,rfl⟩
  rw [show t (m N) = _ from dite_eq_left he] at hn
  exact hbad he.choose (he.choose_spec.symm ▸ hn)

end KiwiLean.P16a.Subcritical
