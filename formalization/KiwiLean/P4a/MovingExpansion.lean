import KiwiLean.P4a.BlockTerminal
import KiwiLean.P4a.LevelExpansion

/-! Convert a perturbed product on unit blocks and a controlled last block
to the exact log-time power-saving estimate. -/
namespace KiwiLean.P4a.Moving
open Filter Real
open scoped RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem terminal_projection_error (L M : V →L[ℝ] V) (x u v w : V) {d e : ℝ}
    (hL : L (v-w) = L (M (v-w))) (hw : L w = d • L u)
    (he : ‖M (v-w)‖ ≤ e) :
    |⟪x,L v⟫ - d * ⟪x,L u⟫| ≤ ‖x‖ * ‖L‖ * e := by
  have heq : ⟪x,L v⟫ - d * ⟪x,L u⟫ = ⟪x,L (M (v-w))⟫ := by
    rw [← hL, map_sub, inner_sub_right, hw, real_inner_smul_right]
  rw [heq, mul_assoc]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

theorem log_expansion (p : ℝ → ℝ) (A : ℕ → V →L[ℝ] V) (L M : V →L[ℝ] V)
    (x u : V) (v w : ℕ → ℝ → V) {θ a b K D : ℝ}
    (hθ : 0 ≤ θ) (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hA : ∀ n : ℕ, 0 < n → ‖A n-L‖ ≤ K*exp (-a*n))
    (hv : ∀ n s, 0 ≤ s → s < 1 → ‖v n s‖ ≤ 1)
    (hL : ∀ n s, 0 ≤ s → s < 1 → L (v n s-w n s) = L (M (v n s-w n s)))
    (hw : ∀ n s, 0 ≤ s → s < 1 → L (w n s) = exp (-θ*s) • L u)
    (he : ∀ n s, 0 ≤ s → s < 1 → ‖M (v n s-w n s)‖ ≤ D*exp (-b*n))
    (hp : ∀ (n : ℕ) s, 0 < n → 0 ≤ s → s < 1 →
      p (n+s) = exp (-θ*n) * ⟪x,A n (v n s)⟫) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧
      ∀ᶠ t in atTop, |exp (θ*t) * p t - ⟪x,L u⟫| ≤ B*exp (-δ*t) := by
  let δ := min a b
  have hδ : 0 < δ := lt_min ha hb
  let B := (‖x‖ * K + ‖x‖ * ‖L‖ * D) * exp (θ+δ)
  refine ⟨B,δ,by dsimp [B]; positivity,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  let n := ⌊t⌋₊
  let s := t-n
  have hnt : (n:ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht)
  have hn : 0 < n := Nat.floor_pos.mpr ht
  have hs : 0 ≤ s := sub_nonneg.mpr hnt
  have hs' : s < 1 := by
    dsimp [s,n]
    have hh := Nat.lt_floor_add_one t
    linarith
  have ht' : (n:ℝ)+s = t := by dsimp [s]; ring
  have hd : 0 < exp (-θ*s) := exp_pos _
  have hid : exp (θ*t) * p t = ⟪x,A n (v n s)⟫ / exp (-θ*s) := by
    rw [← ht',hp n s hn hs hs', ← mul_assoc, ← exp_add]
    rw [show θ * ((n:ℝ)+s)+ -θ * n = θ*s by ring, div_eq_mul_inv, ← exp_neg]
    rw [neg_mul, neg_neg, mul_comm]

  rw [hid]
  have hterm := terminal_projection_error L M x u (v n s) (w n s) (hL n s hs hs')
    (hw n s hs hs') (he n s hs hs')
  have hmain := BlockProduct.terminal_pair_error (A n) L x (v n s) hd (hA n hn) (hv n s hs hs') hterm
  refine hmain.trans ?_
  have hba : exp (-a*n) ≤ exp (-δ*n) := exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_right (min_le_left a b) (Nat.cast_nonneg n)])
  have hbb : exp (-b*n) ≤ exp (-δ*n) := exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_right (min_le_right a b) (Nat.cast_nonneg n)])
  have hinc : exp (θ*s+δ*s) ≤ exp (θ+δ) := exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hs'.le (add_nonneg hθ hδ.le)])
  calc
    _ ≤ (‖x‖ * (K * exp (-δ*n)) + ‖x‖ * ‖L‖ * (D * exp (-δ*n))) / exp (-θ*s) := by
      gcongr
    _ = (‖x‖*K + ‖x‖*‖L‖*D) * exp (θ*s+δ*s) * exp (-δ*t) := by
      have en : (exp (-θ*s))⁻¹ = exp (θ*s) := by rw [← exp_neg]; congr 1; ring
      rw [← ht', div_eq_mul_inv, en]
      rw [show -δ*((n:ℝ)+s) = -δ*n - δ*s by ring]
      rw [exp_add (θ*s), exp_sub]
      field_simp
    _ ≤ _ := by
      unfold B
      gcongr

#print axioms terminal_projection_error
#print axioms log_expansion
end KiwiLean.P4a.Moving
