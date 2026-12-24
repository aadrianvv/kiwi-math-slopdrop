import KiwiLean.R411.EnergyComparison

/-! # Uniform control of the central energy and its first moment

For short intervals ordinary monotonicity of P suffices. For a long
interval the weighted energy is used starting at `max H u`, where u is
the first node. No estimate here grows with the length B of the interval.
-/
noncomputable section
namespace KiwiLean.R411.Central
open Set Real

variable {m : ℕ} {z : Fin m → ℝ} {K B A H a t u c G E : ℝ}

private theorem moment_algebra {p q : ℝ} (ha : 0 < a) (ht : 4*a ≤ t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : t^8*p ≤ 24*((2*a)^8*q)) :
    t*√p ≤ 4*a*√q := by
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq]
  apply (mul_le_mul_iff_right₀ (show 0 < t^6 by have : 0 < t := (by linarith); positivity)).mp
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 6)
    (show 0 ≤ a^2*q by positivity)
  linarith only [he,hh,show 0 ≤ a^8*q by positivity]

theorem moment_long (hk : 8 ≤ K) (hb : 4*H < B) (ha : 0 < A) (hh : 0 < H)
    (hs : (K+1)^2 ≤ A*H) (he : ∀ t, Equation z K B A t)
    (hl : H ≤ a) (ht : 4*a ≤ t) (hu : t ≤ B) :
    t*√(P z A B t) ≤ 4*a*√(P z A B a) := by
  have ha' := hh.trans_le hl
  have hb' : 0 < B := by linarith
  have ht' : a ≤ t := by linarith
  have ht0 := ha'.trans_le ht'
  have haB := ht'.trans hu
  obtain ⟨hc,h1,_⟩ := J_comparison z (by linarith : 0 ≤ K) hb ha hh hs ⟨hl,haB⟩
  have h2 := (J_comparison z (by linarith : 0 ≤ K) hb ha hh hs ⟨hl.trans ht',hu⟩).2.2
  have h3 := J_antitone hk hb' ha he ha' hc ⟨le_rfl,haB⟩ ⟨ht',hu⟩ ht'
  have h4 := width_bounds hb' ⟨ht0.le,hu⟩
  have h5 := width_bounds hb' ⟨ha'.le,haB⟩
  have hp := P_nonneg z ha (ht0.le.trans h4.1)
  have hq := P_nonneg z ha (ha'.le.trans h5.1)
  apply moment_algebra ha' ht hp hq
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0.le h4.1 8) hp,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha'.le.trans h5.1) h5.2 8) hq]

theorem central_decay (hk : 8 ≤ K) (hb : 0 < B) (ha : 0 < A) (hc : 0 < c)
    (hh : c ≤ H) (hs : 4*H < B → (K+1)^2 ≤ A*H)
    (he : ∀ t, Equation z K B A t) (hu : c ≤ u) (ht : t ∈ Icc u B)
    (hG : 0 ≤ G) (hE : u * √(P z A B u) ≤ c*E) :
    (1+G*t)*√(P z A B t) ≤ (1+min B (4*H)*G)*E := by
  have hu0 := hc.trans_le hu
  have ht0 := hu0.trans_le ht.1
  have hH := hc.trans_le hh
  have hpm := P_antitone (by linarith : 0 ≤ K) hb ha he
  have hf : √(P z A B u) ≤ E := by
    apply (mul_le_mul_iff_right₀ hc).mp
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans hE
  have hp : √(P z A B t) ≤ √(P z A B u) :=
    Real.sqrt_le_sqrt (hpm ⟨hu0.le,ht.1.trans ht.2⟩ ⟨ht0.le,ht.2⟩ ht.1)
  have hE0 := (Real.sqrt_nonneg _).trans hf
  have hx : t*√(P z A B t) ≤ min B (4*H)*E := by
    rcases le_or_gt B (4*H) with hs'|hs'
    · rw [min_eq_left hs']
      exact mul_le_mul ht.2 (hp.trans hf) (by positivity) hb.le
    rw [min_eq_right hs'.le]
    let a := max H u
    have hu' : u ≤ a := le_max_right _ _
    have ha' : H ≤ a := le_max_left _ _
    have ha0 := hH.trans_le ha'
    have h1 : a*√(P z A B u) ≤ H*E := by
      unfold a
      rcases le_total H u with h|h
      · rw [max_eq_right h]
        exact hE.trans (mul_le_mul_of_nonneg_right hh hE0)
      rw [max_eq_left h]
      exact mul_le_mul_of_nonneg_left hf hH.le
    have h2 : t*√(P z A B t) ≤ 4*a*√(P z A B u) := by
      rcases le_total t (4*a) with h|h
      · exact mul_le_mul h hp (by positivity) (by positivity)
      have hat : a ≤ t := by linarith
      refine (moment_long hk hs' ha hH (hs hs') he ha' h ht.2).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (hpm ⟨hu0.le,ht.1.trans ht.2⟩ ⟨ha0.le,hat.trans ht.2⟩ hu')) (by positivity)
    linarith only [h1,h2]
  linarith only [hp,hf,mul_le_mul_of_nonneg_left hx hG]

#print axioms moment_long
#print axioms central_decay
end KiwiLean.R411.Central
