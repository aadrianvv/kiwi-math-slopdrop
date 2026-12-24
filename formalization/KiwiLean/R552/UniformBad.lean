import KiwiLean.R552.UniformInputs
import KiwiLean.R552.FixedStrict
import KiwiLean.R552.LargeBlockTransfer
import KiwiLean.R552.QuadraticLowerCutoff

/-!
# An effective floor on high-activity discrepancy at every late exception

This is a finite contrapositive: low-activity control together with the
uniform high-activity obstruction gives a lower bound at weight (1+s)^240,
independent of the number of blocks and of the regular degree.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical
namespace KiwiLean.R552

theorem low_trace_control : LowTraceControl := by
  refine ⟨2073600000, by norm_num, ?_⟩
  intro q d G _ hd hr hg x hx
  exact lowTrace_of_nonblock_twelve G (by omega) (Window.reference_size q d) hr hg hx

namespace Threshold

structure Exception where
  q : ℕ
  d : ℕ
  k : ℕ
  s : ℕ
  G : SimpleGraph (BlockVertices q d)
  hq : 0 < q
  hd : 2 ≤ d
  late : 4 ≤ k
  hk : k+s = q*d
  large : q*d ≤ 12*k
  regular : G.IsRegularOfDegree d
  nonblock : ¬ IsBlockUnion G q d
  violation : matchingCount (blockGraph q d) k ≤ matchingCount G k

namespace Exception

variable (b : Exception)

lemma dpos : 0 < b.d := lt_of_lt_of_le (by decide) b.hd

lemma size_eq : Fintype.card (BlockVertices b.q b.d) = 2*b.q*b.d :=
  Window.reference_size _ _

lemma competition : matchingCount (blockGraph b.q b.d) (b.q*b.d-b.s) ≤
    matchingCount b.G (b.q*b.d-b.s) := by
  rw [← b.hk, Nat.add_sub_cancel]
  exact b.violation

set_option maxHeartbeats 550000 in
theorem floor :
    ∃ B : ℝ, ∀ b : Exception, ∀ z : ℝ, 1/(12*(b.d:ℝ)) ≤ z →
      (b.d:ℝ)/(12*(1+(b.s:ℝ))^2) ≤ z →
      1 ≤ B * ((1+(b.s:ℝ))^240 * logDiscrepancy b.G b.q b.d z) := by
  obtain ⟨C,hC,h⟩ := uniform_rigidity
  obtain ⟨A,hA,hL⟩ := low_trace_control
  refine ⟨1000000*A*C^120, ?_⟩
  intro x z hx hz
  let H := 1+(x.s:ℝ)
  let P := C * H^2
  let D := logDiscrepancy x.G x.q x.d z
  have he : 1 ≤ H := by unfold H; simp
  have hu : H ≤ H^2 := by simpa only [pow_one] using pow_le_pow_right₀ he (show 1 ≤ 2 by decide)
  have hc : C ≤ P := le_mul_of_one_le_right (by linarith only [hC]) (he.trans hu)
  have hp : 1 ≤ P := by linarith only [hC,hc]
  have hk : 24*H^2 ≤ P := mul_le_mul_of_nonneg_right (by linarith only [hC]) (sq_nonneg _)
  have hh : H ≤ 24*H^2 := by linarith only [hu,he]
  have hd : 0 < (x.d:ℝ) := by exact_mod_cast x.dpos
  have hd' : 0 ≤ D := logDiscrepancy_nonneg x.G x.dpos x.size_eq x.regular
    ((by positivity : 0 ≤ 1/(12*(x.d:ℝ))).trans hx)
  have hw := Switch.errorRatio_nonneg x.G x.regular
  have hu' : 2*(x.d:ℝ)/(24*H^2) ≤ z := by
    rw [show 2*(x.d:ℝ)/(24*H^2) = x.d/(12*H^2) by field_simp; norm_num]
    exact hz
  by_contra! hsmall
  have ht : P^120 * (A * D) ≤ 1/1000000 := by
    have hpow : P^120 = C^120 * H^240 := by unfold P; rw [mul_pow,← pow_mul]
    rw [hpow]
    change 1000000*A*C^120 * (H^240 * D) < 1 at hsmall
    linarith only [hsmall]
  have hl := (mul_le_mul_of_nonneg_left (hL x.G x.hq x.hd x.regular x.nonblock z hx)
    (pow_nonneg (zero_le_one.trans hp) 120)).trans ht
  rw [mul_add] at hl
  have hp' := pow_le_pow_right₀ hp (show 40 ≤ 120 by decide)
  apply x.nonblock
  refine h x.G x.hq x.size_eq x.regular hc (hh.trans hk) (he.trans hh) hk hu' ?_ ?_ ?_ x.competition
  · have hs : P^120 * (1/(x.d:ℝ))^3 ≤ 1 := by
      linarith only [hl,mul_nonneg (pow_nonneg (zero_le_one.trans hp) 120) hw]
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at hs
    exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hd.le (by rw [← pow_mul]; exact hs)
  · rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right hp' hw).trans ?_
    exact (le_add_of_nonneg_left (mul_nonneg (pow_nonneg (zero_le_one.trans hp) 120)
      (pow_nonneg (by positivity : 0 ≤ 1 / (x.d:ℝ)) 3))).trans hl
  · rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right hp' hd').trans ?_
    have hb := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd' hA)
      (pow_nonneg (zero_le_one.trans hp) 120)
    exact (hb.trans ht).trans (by norm_num : (1:ℝ)/1000000 ≤ 1)

#print axioms floor
end Exception
end Threshold
end KiwiLean.R552
