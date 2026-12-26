import KiwiLean.S0003.Obstacle

/-! The equilibrium functional on the form domain is positive and
supported on the target. No differentiability or regularity of the
obstacle boundary is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Rayleigh

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Q : Form F} {K : Submodule ℝ F}

lemma linear_obstacle (T : Trace Q K) (h : admissible Q K) {f : F}
    (above : T.positive (f - Q.one)) :
    capacity Q K * (1 - 2*Q.mean f) ≤ Q.energy f := by
  obtain ⟨v,hv,mv,b⟩ := T.truncate f above
  have B := capacity_test Q K hv
  rw [map_sub,Q.normalized,Q.shift] at B
  exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Q.mean v)])
    (capacity_nonneg Q K h)).trans (B.trans b)

lemma variation_nonneg {z E : ℝ} (nn : 0 ≤ E)
    (test : ∀ t : ℝ, 0 ≤ t → 0 ≤ 2*t*z + t^2*E) : 0 ≤ z := by
  by_contra! h
  let t := -z / (1 + E)
  have p : 0 < t := div_pos (neg_pos.mpr h) (by positivity)
  have eq : t * (1+E) = -z := div_mul_cancel₀ _ (by positivity)
  have a : 2*z + t*E < 0 := by linarith
  nlinarith [test t p.le, mul_neg_of_pos_of_neg p a]

structure Equilibrium (Q : Form F) (K : Submodule ℝ F) where
  trace : Trace Q K
  add_null : ∀ f, trace.positive f → ∀ g ∈ K, trace.positive (f + g)
  v : F
  hit : Q.one - v ∈ K
  mean : Q.mean v = 0
  minimal : Q.energy v = capacity Q K
  pair : F →ₗ[ℝ] ℝ
  expand : ∀ (t : ℝ) f, Q.energy (v + t • f) =
    Q.energy v + 2*t*pair f + t^2*Q.energy f

namespace Equilibrium
variable (e : Equilibrium Q K)

def charge : F →ₗ[ℝ] ℝ := e.pair + capacity Q K • Q.mean

lemma charge_apply (f : F) : e.charge f = e.pair f + capacity Q K * Q.mean f := rfl

theorem positive {f : F} (h : e.trace.positive f) : 0 ≤ e.charge f := by
  rw [charge_apply]
  apply variation_nonneg (Q.nn f)
  intro t ht
  have above : e.trace.positive (e.v + t • f - Q.one) := by
    rw [show e.v + t • f - Q.one = t • f + (e.v - Q.one) by abel]
    exact e.add_null _ (e.trace.scale f h t ht) _ (by rw [← neg_sub];exact K.neg_mem e.hit)
  have L := linear_obstacle e.trace ⟨e.v,e.hit,e.mean⟩ above
  rw [map_add,map_smul,smul_eq_mul,e.mean,zero_add,e.expand,e.minimal] at L
  linarith

lemma supported {f : F} (h : f ∈ K) : e.charge f = 0 := by
  have B := e.positive (e.trace.zero _ (K.neg_mem h))
  rw [map_neg] at B
  exact le_antisymm (by linarith) (e.positive (e.trace.zero _ h))

lemma mass : e.charge Q.one = capacity Q K := by
  have M := e.supported e.hit
  rw [map_sub,sub_eq_zero] at M
  have L := e.expand (-1) e.v
  have J := Q.hom 0 e.v
  rw [zero_smul] at J
  rw [neg_one_smul,add_neg_cancel] at L
  rw [M,charge_apply,e.mean,mul_zero,add_zero,← e.minimal]
  linarith

end Equilibrium
end KiwiLean.S0003.Rayleigh
