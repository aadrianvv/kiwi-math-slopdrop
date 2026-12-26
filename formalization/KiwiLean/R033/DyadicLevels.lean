import KiwiLean.R033.ConfigProbability
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
/-! Unbounded measurable marks are divided using true disjoint
dyadic half-open intervals. In particular this still works when
the original coefficient distribution has atoms at the thresholds. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Filter Real Finset
open scoped ENNReal

theorem dyadic_bin_exists {x v:ℝ}(vp:0<v)(large:v≤x):
    ∃k:ℕ,(2:ℝ)^k*v≤x ∧ x<(2:ℝ)^(k+1)*v:=by
  obtain ⟨k,lo,hi⟩:=exists_nat_pow_near (x:=x/v) ((one_le_div vp).mpr large) (show (1:ℝ)<2 by norm_num)
  exact ⟨k,(le_div_iff₀ vp).mp lo,(div_lt_iff₀ vp).mp hi⟩

noncomputable def dyadBin (v x:ℝ):Option ℕ:=by
  classical
  exact if h:0<v ∧ v≤x then some (dyadic_bin_exists h.1 h.2).choose else none

theorem dyadBin_eq_some {v x:ℝ}(vp:0<v)(k:ℕ):
   dyadBin v x=some k ↔ (2:ℝ)^k*v≤x ∧ x<(2:ℝ)^(k+1)*v:=by
  classical
  by_cases large:v≤x
  · have h:0<v ∧ v≤x:=⟨vp,large⟩
    let j:=(dyadic_bin_exists vp large).choose
    have H:(2:ℝ)^j*v≤x ∧ x<(2:ℝ)^(j+1)*v:=(dyadic_bin_exists vp large).choose_spec
    have e:dyadBin v x=some j:=by simp [dyadBin,h,j]
    rw [e,Option.some.injEq]
    constructor
    · rintro rfl;exact H
    · rintro ⟨lo,hi⟩
      rcases lt_trichotomy j k with jk|jk|jk
      · have z: (2:ℝ)^(j+1)*v≤(2:ℝ)^k*v:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) jk) vp.le
        exact False.elim ((not_lt_of_ge (z.trans lo)) H.2)
      · exact jk
      · have z: (2:ℝ)^(k+1)*v≤(2:ℝ)^j*v:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) jk) vp.le
        exact False.elim ((not_lt_of_ge (z.trans H.1)) hi)
  · have sm:x<v:=lt_of_not_ge large
    have E:dyadBin v x=none:=by simp [dyadBin,large]
    rw [E]
    simpa only [reduceCtorEq,false_iff,not_and] using
      (fun z: (2:ℝ)^k*v≤x=>False.elim ((not_le_of_gt sm)
        ((le_mul_of_one_le_left vp.le (one_le_pow₀ (by norm_num))).trans z)) :
         (2:ℝ)^k*v≤x→¬ x<(2:ℝ)^(k+1)*v)

theorem dyadBin_eq_none {v x:ℝ}(vp:0<v):dyadBin v x=none ↔ x<v:=by
  classical
  by_cases hx:v≤x
  · simp [dyadBin,hx,vp,not_lt.mpr hx]
  · simp [dyadBin,hx,lt_of_not_ge hx]

theorem dyadBin_measurable_level {Ω:Type*} [MeasurableSpace Ω] {v:ℝ}(vp:0<v)
    {e:Ω→ℝ}(me:Measurable e)(c:Option ℕ):MeasurableSet {w|dyadBin v (e w)=c}:=by
  cases c with
  | none=>simpa only [dyadBin_eq_none vp] using measurableSet_lt me (measurable_const (a:=v))
  | some k=>simpa only [dyadBin_eq_some vp k,Set.ofPred_and] using
      (measurableSet_le (measurable_const (a:=(2:ℝ)^k*v)) me).inter (measurableSet_lt me (measurable_const (a:=(2:ℝ)^(k+1)*v)))

theorem no_large_controls_all {ι:Type*}(v e:ι→ℝ)(vp:∀i,0<v i)(K:ℕ)
    (small:¬hasLarge K (fun i=>dyadBin (v i) (e i))):
    ∀i,e i≤(2:ℝ)^K*v i:=by
  intro i
  cases h:dyadBin (v i) (e i) with
  | none=>
    exact ((dyadBin_eq_none (vp i)).mp h).le.trans (le_mul_of_one_le_left (vp i).le (one_le_pow₀ (by norm_num)))
  | some k=>
    have notlarge:¬K≤k:=fun hk=>small ⟨i,k,h,hk⟩
    exact ((dyadBin_eq_some (vp i) k).mp h).2.le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.lt_of_not_ge notlarge)) (vp i).le)
#print axioms dyadBin_measurable_level
#print axioms no_large_controls_all
end KiwiLean.R033
