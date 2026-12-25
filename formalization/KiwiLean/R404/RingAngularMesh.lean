import KiwiLean.R404.RingAngularWitness

/-! # A one-sided mesh comparison with no uniformity over target geometries

The far mesh threshold may depend on the *individual* source object.
Quantifier exchange is valid because a single source witness controls
all target coefficients. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Filter

/-- Only the eventual lower bound on the positive coefficients is needed
for the additive tolerance in the event masses. The other coefficients
are discharged on the source mesh. -/
theorem mesh_transfer {X I : Type*} {L : Filter I} {τ l c h B : ℝ}
    (tp : 0 < τ) (lp : 0 < l) (cp : 0 < c) (hp : 0 ≤ h)
    (budget : h*(B/c+1) ≤ l*τ/4)
    (W : X → Prop) (V : I → X → Prop) (a r b : X → ℝ)
    (r' b' : I → X → ℝ) (s : ℝ) (s' : I → ℝ)
    (large : ∃ q, W q ∧ 2*τ < a q) (cap : ∀ q, W q → a q ≤ 1)
    (pos : 0 < s) (box : ∀ q, W q → 0 ≤ b q ∧ b q ≤ s ∧ 0 ≤ r q ∧ r q ≤ B)
    (box' : ∀ᶠ j in L, c ≤ s' j ∧ ∀ q, V j q → 0 ≤ b' j q ∧ b' j q ≤ s' j)
    (small : ∀ q, W q → l*(a q-2*τ) ≤ b q/s*r q)
    (matchQ : ∀ q, W q → 3*τ/2 < a q → ∀ᶠ j in L, ∃ v, V j v ∧
      a q-τ/4 ≤ a v ∧ b' j v ≤ b q+h ∧ s-b q ≤ s' j-b' j v+h ∧ r' j v ≤ r q+h) :
    ∀ᶠ j in L, ∀ K : ℝ, 0 < K →
      (∀ v, V j v → K*(a v-τ) ≤ b' j v/s' j * r' j v) →
       ∀ q, W q → K*(a q-2*τ) ≤ b q/s * r q := by
  let f (q : X) := b q/s*r q
  have nn (q : X) (wq : W q) : 0 ≤ f q :=
    mul_nonneg (div_nonneg (box q wq).1 pos.le) (box q wq).2.2.1
  obtain ⟨q,wq,active,witness⟩ := one_witness W a f tp lp large nn cap
  filter_upwards [matchQ q wq active,box'] with j ex jbox
  obtain ⟨v,wv,angular,num,miss,rad⟩ := ex
  obtain ⟨cm,rec⟩ := jbox
  obtain ⟨bn0,bn1,xn0,xnB⟩ := box q wq
  obtain ⟨bm0,bm1⟩ := rec v wv
  have cmp := signed_price cp hp pos cm bn0 bm0 bn1 bm1 xn0 xnB num miss rad
  intro K kp supports
  by_cases kl : l ≤ K
  · apply witness K kl
    dsimp [f]
    have av := mul_le_mul_of_nonneg_left angular kp.le
    have slack := mul_le_mul_of_nonneg_right kl tp.le
    linarith only [supports v wv,cmp,budget,av,slack]
  intro x wx
  by_cases good : 2*τ ≤ a x
  · exact (mul_le_mul_of_nonneg_right (le_of_not_ge kl) (sub_nonneg.mpr good)).trans (small x wx)
  · exact (mul_nonpos_of_nonneg_of_nonpos kp.le (sub_nonpos.mpr (le_of_not_ge good))).trans (nn x wx)

#print axioms mesh_transfer
end KiwiLean.R404.RingTransfer
