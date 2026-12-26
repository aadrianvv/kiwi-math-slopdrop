import KiwiLean.S0009.CoinStop

/-! Generating functions of the local time at a single site.
The mark is translated exactly at a cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

lemma join_trace (ν : Measure Word) {A : Set Word} (h : Stop A) (B : Set Word) :
    ν (join A B) = ∑' u : A, ν ((fun v => u.val++v) '' B) := by
  let T (u : A) := (fun v => u.val++v) '' B
  have E : join A B = ⋃ u, T u := by
    ext w
    rw [mem_iUnion]
    exact ⟨fun ⟨u,a,v,b,e⟩ => ⟨⟨u,a⟩,v,b,e⟩,fun ⟨u,v,b,e⟩ => ⟨u,u.property,v,b,e⟩⟩
  have F : Pairwise (Function.onFun Disjoint T) := by
    intro x y ne
    apply Set.disjoint_left.mpr
    rintro w ⟨u,_,e⟩ ⟨v,_,g⟩
    exact ne (Subtype.ext (h.unique x.property y.property (e.trans g.symm)))
  rw [E]
  exact measure_iUnion F (fun _ => word_meas _)

namespace Coin
variable (P : Coin)

def mark (z : ℤ) (s : ℝ) : Measure Word :=
  Measure.sum (fun w : Word =>
    (ENNReal.ofReal (P.ticket w) * (ENNReal.ofReal s)^(localCount w z)) • Measure.dirac w)

lemma mark_full (z : ℤ) (s : ℝ) (A : Set Word) :
    P.mark z s A = ∑' w : A, ENNReal.ofReal (P.ticket w) *
      (ENNReal.ofReal s)^(localCount w z) := by
  rw [tsum_subtype A (fun w => ENNReal.ofReal (P.ticket w) *
    (ENNReal.ofReal s)^(localCount w z)),mark,Measure.sum_apply _ (word_meas _)]
  refine tsum_congr fun w => ?_
  by_cases q : w ∈ A <;> simp [q]

lemma mark_le (z : ℤ) {s : ℝ} (p : s ≤ 1) (A : Set Word) :
    P.mark z s A ≤ P.law A := by
  rw [mark_full,full]
  exact ENNReal.tsum_le_tsum fun _ => mul_le_of_le_one_right bot_le
    (pow_le_one₀ bot_le (ENNReal.ofReal_le_one.mpr p))

lemma mark_finite (z : ℤ) {s : ℝ} (p : s ≤ 1) {A : Set Word} (h : Stop A) :
    P.mark z s A ≠ ∞ :=
  ne_of_lt ((P.mark_le z p A).trans_lt (P.finite h).lt_top)

lemma mark_append (z : ℤ) (s : ℝ) (u : Word) (A : Set Word) :
    P.mark z s ((fun v => u++v) '' A) =
      ENNReal.ofReal (P.ticket u)*(ENNReal.ofReal s)^(localCount u z) * P.mark (z-tip u) s A := by
  rw [mark_full,mark_full,tsum_image
    (fun w => ENNReal.ofReal (P.ticket w) * (ENNReal.ofReal s)^(localCount w z))
    (show Function.Injective (fun v => u++v) from fun _ _ e => List.append_cancel_left e).injOn,
    ←ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [ticket_append,ENNReal.ofReal_mul (P.ticket_nn _),localCount_append,pow_add]
  ac_rfl

lemma mark_join {A : Set Word} (h : Stop A) {a : ℤ} (e : ∀ w ∈ A, tip w = a)
    (B : Set Word) (z : ℤ) (s : ℝ) :
    (P.mark z s).real (join A B) = (P.mark z s).real A * (P.mark (z-a) s).real B := by
  unfold Measure.real
  rw [join_trace _ h,←ENNReal.toReal_mul,mark_full _ _ _ A,←ENNReal.tsum_mul_right]
  congr 1
  exact tsum_congr fun u => by rw [mark_append,e _ u.property]

lemma mark_low {A : Set Word} (h : Stop A) {z : ℤ} {n : ℕ}
    (b : ∀ w ∈ A, localCount w z ≤ n) {s : ℝ} (sn : 0 ≤ s) (p : s ≤ 1) :
    P.law.real A * s^n ≤ (P.mark z s).real A := by
  have H : P.law A * (ENNReal.ofReal s)^n ≤ P.mark z s A := by
    rw [P.full,←ENNReal.tsum_mul_right,P.mark_full]
    exact ENNReal.tsum_le_tsum fun w => mul_le_mul_right
      (pow_le_pow_of_le_one bot_le (ENNReal.ofReal_le_one.mpr p) (b _ w.property)) _
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal sn]
    using ENNReal.toReal_mono (P.mark_finite z p h) H

lemma mark_fixed {A : Set Word} {z : ℤ} {n : ℕ}
    (b : ∀ w ∈ A, localCount w z = n) {s : ℝ} (sn : 0 ≤ s) :
    (P.mark z s).real A = P.law.real A * s^n := by
  have H : P.mark z s A = P.law A * (ENNReal.ofReal s)^n := by
    rw [P.full,←ENNReal.tsum_mul_right,P.mark_full]
    exact tsum_congr fun w => by rw [b _ w.property]
  simp only [measureReal_def,H,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal sn]

end Coin
end KiwiLean.S0009
