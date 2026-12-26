import KiwiLean.S0009.BiasTail
import KiwiLean.S0009.CentralComparison
import KiwiLean.S0009.Subdivide

/-! Central atoms have the matching inverse-square-root lower
bound, with the parity of the walk retained explicitly. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

lemma tip_parity (w : Word) : tip w % 2 = (w.length:ℤ) % 2 := by
  induction w with
  | nil => simp
  | cons b w h =>
    have H : step b = 1 ∨ step b = -1 := by cases b <;> simp [step]
    simp only [tip_cons,List.length_cons]
    omega

namespace Tilt
variable (V : Tilt)

def atTime (n : ℕ) := V.drift.law.restrict (duration n)

instance atTime_prob (n : ℕ) : IsProbabilityMeasure (V.atTime n) := by
  constructor
  rw [atTime,Measure.restrict_apply_univ,Coin.length_law,V.drift_eq,ENNReal.ofReal_one,one_pow]

lemma atTime_atom (n : ℕ) (z : ℤ) :
    (V.atTime n).real {w | tip w = z} = V.drift.endpoint n z := by
  rw [atTime,measureReal_def,Measure.restrict_apply (word_meas _),inter_comm];rfl

def middle (n : ℕ) : Set Word := {w | |(tip w:ℝ)-n*V.speed| ≤ 8*√n}

lemma middle_mass {n : ℕ} (p : 128 ≤ √n) (q : V.speed ≤ 1/2) :
    1/2 ≤ (V.atTime n).real (V.middle n ∩ duration n) := by
  let A (t : ℝ) := {w : Word | 8*√n ≤ t*(tip w-n*V.speed)}
  have H (t : ℝ) (s : t^2 = 1) : (V.atTime n).real (A t) ≤ exp (-16) := by
    rw [atTime,measureReal_def,Measure.restrict_apply (word_meas _),inter_comm]
    exact V.bulk_tail p q t s
  have B : duration n ⊆ V.middle n ∩ duration n ∪ (A 1 ∪ A (-1)) := by
    intro w hw
    by_cases b : w ∈ V.middle n
    · exact Or.inl ⟨b,hw⟩
    change ¬ |(tip w:ℝ)-n*V.speed| ≤ 8*√n at b
    rw [abs_le,not_and_or] at b
    right
    simp only [A,mem_union,mem_ofPred_eq]
    rcases b with b|b
    · right;linarith
    left;linarith
  have D : (V.atTime n).real (duration n) = 1 := by
    rw [atTime,measureReal_def,Measure.restrict_apply (word_meas _),inter_self,Coin.length_law,
      V.drift_eq,ENNReal.ofReal_one,one_pow,ENNReal.toReal_one]
  have F := ((measureReal_mono (μ := V.atTime n) B).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add (H 1 (by norm_num)) (H (-1) (by norm_num)))))
  have E : exp (-16) ≤ 1/4 := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (16:ℝ)])
  linarith

def atomConstant := 1/(66*exp 6144)
lemma atomConstant_pos : 0 < atomConstant := by unfold atomConstant;positivity

theorem atom_lower {n : ℕ} (p : 128 ≤ √n) (q : V.speed ≤ 1/2) {z : ℤ}
    (b : |(z:ℝ)-n*V.speed| ≤ 8*√n) (e : z%2 = (n:ℤ)%2) :
    atomConstant/√n ≤ V.drift.endpoint n z := by
  have R : V.drift.Regular V.speed := ⟨V.drift_eq,V.drift_diff,
    by rw [abs_of_pos V.speed_pos];linarith⟩
  let K := ⌊16*√n⌋₊
  let N := 2*K+1
  let A (i : ℕ) := (V.middle n ∩ duration n) ∩ {w | tip w = z-K+i}
  have T : (V.atTime n).real (V.middle n ∩ duration n) ≤
      N*(exp 6144*V.drift.endpoint n z) := by
    apply child_measure N A
    · intro i _
      rcases Set.eq_empty_or_nonempty (A i) with h|⟨w,hw⟩
      · rw [h,measureReal_empty]
        exact mul_nonneg (exp_pos _).le (V.drift.endpoint_nn _ _)
      have L : w.length = n := hw.1.2
      have E : tip w = z-K+i := hw.2
      apply (measureReal_mono (show A i ⊆ {v | tip v = tip w} from
        fun _ h => (show tip _ = _ from h.2).trans E.symm)).trans
      rw [V.atTime_atom]
      exact R.compare p (by rw [tip_parity,L,e]) hw.1.1 b
    rintro w ⟨hw,l⟩
    have H : |(tip w:ℝ)-n*V.speed| ≤ 8*√n := hw
    have F : (tip w-z).natAbs ≤ K := by
      apply Nat.le_floor
      rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp H).1,(abs_le.mp b).2],
        by linarith [(abs_le.mp H).2,(abs_le.mp b).1]⟩
    exact ⟨(tip w-z+K).toNat,by unfold N;omega,⟨hw,l⟩,by
      change tip w = z-K+↑(tip w-z+K).toNat
      omega⟩
  have C : (N:ℝ) ≤ 33*√n := by
    unfold N
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 16*√n)]
  have G := ((V.middle_mass p q).trans T).trans (mul_le_mul_of_nonneg_right C
    (mul_nonneg (exp_pos _).le (V.drift.endpoint_nn _ _)))
  have np : 0 < √n := by linarith
  unfold atomConstant
  field_simp
  linarith

end Tilt
end KiwiLean.S0009
