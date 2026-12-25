import KiwiLean.R404.RingAngularWitness

/-! # Multiplicative signed comparison, without a lower arm-density cutoff

A mesh may give the two nonzero outcomes a different common
normalization. A bounded multiplicative *odds* error is enough. Thus
one need not estimate the absolute probability of a narrowing four-arm
annulus. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Filter

theorem relative_price {sn sm bn bm xn xm u t : ℝ} (one : 1 ≤ u)
    (snpos : 0 < sn) (smpos : 0 < sm)
    (bn0 : 0 ≤ bn) (bm0 : 0 ≤ bm) (bn1 : bn ≤ sn) (_bm1 : bm ≤ sm)
    (xn0 : 0 ≤ xn) (hit : bm ≤ t*u*bn) (miss : t*(sn-bn) ≤ u*(sm-bm))
    (scale : xm ≤ u*xn) :
    (bm/sm)*xm ≤ u^3*((bn/sn)*xn) := by
  have up : 0 ≤ u := zero_le_one.trans one
  have p := mul_le_mul_of_nonneg_right hit (sub_nonneg.mpr bn1)
  have q := mul_le_mul_of_nonneg_left miss (mul_nonneg up bn0)
  have odds : bm*(sn-bn) ≤ u^2*bn*(sm-bm) := by linarith only [p,q]
  have paid := mul_le_mul_of_nonneg_right (show 1 ≤ u^2 from one_le_pow₀ one) (mul_nonneg bm0 bn0)
  have raw : bm*sn ≤ u^2*bn*sm := by nlinarith only [odds,paid]
  have price : bm/sm ≤ u^2*(bn/sn) := by
    rw [← mul_div_assoc,div_le_div_iff₀ smpos snpos]
    exact raw
  have h1 := mul_le_mul_of_nonneg_left scale (div_nonneg bm0 smpos.le)
  have h2 := mul_le_mul_of_nonneg_right price (mul_nonneg up xn0)
  exact (h1.trans h2).trans_eq (by ring)

/-- Uniformity over remote meshes for the single witness only; both
the reweighting factor and the witness geometry may depend on the
target mesh. -/
theorem relative_mesh {X I : Type*} {L : Filter I} {τ l u : ℝ}
    (tp : 0 < τ) (lp : 0 < l) (one : 1 ≤ u)
    (W : X → Prop) (V : I → X → Prop) (a r b : X → ℝ)
    (r' b' : I → X → ℝ) (s : ℝ) (s' : I → ℝ)
    (large : ∃ q, W q ∧ 2*τ < a q) (cap : ∀ q, W q → a q ≤ 1)
    (pos : 0 < s) (box : ∀ q, W q → 0 ≤ b q ∧ b q ≤ s ∧ 0 ≤ r q)
    (box' : ∀ᶠ j in L, 0 < s' j ∧ ∀ q, V j q → 0 ≤ b' j q ∧ b' j q ≤ s' j)
    (small : ∀ q, W q → l*(a q-2*τ) ≤ b q/s*r q)
    (matchQ : ∀ q, W q → 3*τ/2 < a q → ∀ᶠ j in L, ∃ v, V j v ∧
      a q-τ/2 ≤ a v ∧ r' j v ≤ u*r q ∧ ∃ t : ℝ, 0 < t ∧
        b' j v ≤ t*u*b q ∧ t*(s-b q) ≤ u*(s' j-b' j v)) :
    ∀ᶠ j in L, ∀ K : ℝ, 0 < K →
      (∀ v, V j v → K*(a v-τ) ≤ b' j v/s' j * r' j v) →
       ∀ q, W q → (K/u^3)*(a q-2*τ) ≤ b q/s * r q := by
  let f (q : X) := b q/s*r q
  have nn (q : X) (wq : W q) : 0 ≤ f q :=
    mul_nonneg (div_nonneg (box q wq).1 pos.le) (box q wq).2.2
  obtain ⟨q,wq,active,witness⟩ := one_witness W a f tp lp large nn cap
  filter_upwards [matchQ q wq active,box'] with j ex jbox
  obtain ⟨v,wv,angular,rad,t,_,hit,miss⟩ := ex
  obtain ⟨sp,rec⟩ := jbox
  obtain ⟨bn0,bn1,xn0⟩ := box q wq
  obtain ⟨bm0,bm1⟩ := rec v wv
  have cmp := relative_price one pos sp bn0 bm0 bn1 bm1 xn0 hit miss rad
  have up : 0 < u^3 := pow_pos (zero_lt_one.trans_le one) _
  intro K kp supports
  by_cases kl : l ≤ K/u^3
  · apply witness _ kl
    dsimp [f]
    rw [div_mul_eq_mul_div,div_le_iff₀ up]
    have ang := mul_le_mul_of_nonneg_left angular kp.le
    linarith only [supports v wv,cmp,ang]
  intro x wx
  by_cases good : 2*τ ≤ a x
  · exact (mul_le_mul_of_nonneg_right (le_of_not_ge kl) (sub_nonneg.mpr good)).trans (small x wx)
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_pos kp up).le (sub_nonpos.mpr (le_of_not_ge good))).trans (nn x wx)

#print axioms relative_price
#print axioms relative_mesh
end KiwiLean.R404.RingTransfer
