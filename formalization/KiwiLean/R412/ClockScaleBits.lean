import KiwiLean.R412.ClockFixedPoint
import KiwiLean.R412.RationalScales

/-!
# R412: the bit size of every scale used by the rational clock

These bounds depend on the encoding of the kit and the word count,
not the number of possible partitions. The formula uses a generous
linear common bound in order to share one grid at all levels.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Exact
open Adaptive Adaptive.Rescale

variable {x : ℚ} {b : ℕ}

lemma pow_short (hx : Short b x) (n : ℕ) : Short (b*n+b*n) (x^n) := by
  have he (k : ℕ) : MeshRat (x.den^k) (b*k) (x^k) := by
    induction k with
    | zero =>
      simp only [pow_zero,mul_zero]
      exact ⟨⟨1,by simp⟩,by simp⟩
    | succ k ih =>
      rw [pow_succ,pow_succ,Nat.mul_succ]
      exact ih.mul ⟨⟨_,Rat.mul_den_eq_num _⟩,hx.bound⟩
  apply (he n).short (pow_pos x.den_pos _)
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx.1 _

namespace Kit
variable {X I : Type*} {M N m : ℕ} {Q : Kit X I M N m}

structure InputBits (Q : Kit X I M N m) (b : ℕ) : Prop where
  cover : ∀ x, x ∈ Q.vertices
  values : ∀ i, Short b (Q.values i)
  K : Short b Q.K
  param : Short b Q.b
  s : ∀ h ≤ N, Short b (Q.s h)
  profile : ∀ h ≤ N, ∀ x y, Short b (Q.profile h x y)
  mass : ∀ i ∈ Q.labels.labels, Short b (Q.labels.mass i)

def radixBits (M b : ℕ) := 16384*(M+b+1)

lemma radix_ge : b ≤ radixBits M b := by unfold radixBits; omega

lemma alpha_bits (M : ℕ) : Short (4*(7+M)) (α M) := by
  have hm := Short.nat (n := M) (b := M) Nat.lt_two_pow_self.le
  have hc : Short 7 100 := by norm_num [Short]
  exact (Short.one (b := 0) |>.divide (hc.times hm)).mono (by omega)

lemma InputBits.lam_bits (H : Q.InputBits b) :
    Short (2*(4*(7+M)+2*(17+b))) Q.lamQ := by
  have hc : Short 17 100000 := by norm_num [Short]
  exact ((alpha_bits M).divide (hc.times H.param)).mono (by omega)

lemma InputBits.theta_raw (H : Q.InputBits b) :
    Short (2*(2*(4*(7+M)+2*(17+b))+2*(2*(10+4*b)+M))) Q.θ := by
  have hc : Short 10 1000 := by norm_num [Short]
  have hm := Short.nat (n := M) (b := M) Nat.lt_two_pow_self.le
  exact (H.lam_bits.divide ((hc.times (pow_short H.param 2)).times hm)).mono (by omega)

lemma InputBits.theta_bits (H : Q.InputBits b) : Short (radixBits M b) Q.θ :=
  H.theta_raw.mono (by unfold radixBits; omega)

lemma InputBits.width_raw (H : Q.InputBits b) {h : ℕ} (hh : h ≤ N) :
    Short (2*(2*(b+2*(4*(7+M)+2*(17+b)))+2*(10+4*b))) (Q.v h) := by
  have hc : Short 10 1000 := by norm_num [Short]
  exact (((H.s h hh).times H.lam_bits).divide (hc.times (pow_short H.param 2))).mono (by omega)

theorem InputBits.all_scales (H : Q.InputBits b) {h : ℕ} (hh : h ≤ N) :
    Short (radixBits M b) (α M/2) ∧ Short (radixBits M b) (Q.v h) ∧
    Short (radixBits M b) (Q.u h) ∧ Short (radixBits M b) Q.θ ∧
    Short (radixBits M b) Q.cap := by
  have hm := Short.nat (n := M) (b := M) Nat.lt_two_pow_self.le
  have hc : Short 7 100 := by norm_num [Short]
  have hr : Short 27 100000000 := by norm_num [Short]
  have ht : Short 1 2 := by norm_num [Short]
  refine ⟨((alpha_bits M).divide ht).mono ?_,(H.width_raw hh).mono ?_,
    ((H.width_raw hh).divide (hc.times hm)).mono ?_,H.theta_bits,
    ((hc.times (H.K.times (pow_short (hr.times hm) 12))).divide H.theta_raw).mono ?_⟩ <;>
    unfold radixBits <;> omega

#print axioms InputBits.all_scales
end Kit
end KiwiLean.R412.Bump.Exact
