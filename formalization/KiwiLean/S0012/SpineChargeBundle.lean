import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Compact proof unit; grouping only shared imports, no assumptions weakened. -/

/-! The small-martingale-weight estimate used in strict dimension drop.
A distributional smoothing inequality gives an exponential bound at each
exponentially shrinking scale; no regularity of the distribution is assumed. -/
namespace KiwiLean.S0012
open Filter
open scoped Topology
noncomputable section

/-- Iteration of the small-tail contraction at the geometric scale. -/
theorem small_tail_iterate (F : ℝ→ℝ) (mono : Monotone F) (m p x₀ : ℝ)
    (hm : 1<m) (hp : 0 ≤ p) (hp1 : p<1) (hx : 0<x₀)
    (hF : ∀ x, 0 ≤ F x) (hsmall : F x₀ ≤ 1/2)
    (rec : ∀ x>0, F x ≤ p*F (m*x)+(1-p)*F (m*x)^2) :
    ∀ n : ℕ, F (x₀/(m^n))  ≤  ((1+p)/2)^n := by
  have mpos : 0<m := zero_lt_one.trans hm
  have qpos : 0 ≤ (1+p)/2 := by linarith
  intro n
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have he : m*(x₀/m^(n+1))=x₀/m^n := by field_simp [pow_succ, mpos.ne']; ring
    have hb : F (x₀/m^n) ≤ 1/2 := (mono (div_le_self hx.le (one_le_pow₀ hm.le))).trans hsmall
    have hsq : F (x₀/m^n)^2  ≤  (1/2)*F (x₀/m^n) := by nlinarith [mul_nonneg (hF (x₀/m^n)) (sub_nonneg.mpr hb)]
    calc
      _  ≤  p*F (m*(x₀/m^(n+1)))+(1-p)*F (m*(x₀/m^(n+1)))^2 := rec _ (div_pos hx (pow_pos mpos _))
      _  ≤  p*F (x₀/m^n)+(1-p)*((1/2)*F (x₀/m^n)) := by rw [he]; gcongr
      _ = ((1+p)/2)*F (x₀/m^n) := by ring
      _  ≤  ((1+p)/2)*((1+p)/2)^n := mul_le_mul_of_nonneg_left ih qpos
      _ = ((1+p)/2)^(n+1) := by rw [pow_succ,mul_comm]

/-- From a distributional recurrence and right continuity at zero, derive
an exponential decay at every exponentially shrinking sequence. -/
theorem small_tail_exp (F : ℝ→ℝ) (mono : Monotone F) (m p a x₀ : ℝ)
    (hm : 1<m) (hp : 0 ≤ p) (hp1 : p<1) (ha : 0<a)
    (hF : ∀ x, 0 ≤ F x) (hx : 0<x₀) (hsmall : F x₀ ≤ 1/2)
    (rec : ∀ x>0, F x ≤ p*F (m*x)+(1-p)*F (m*x)^2) :
    ∃ c>0, ∀ᶠ n : ℕ in atTop, F (Real.exp (-a*(n:ℝ)))  ≤  Real.exp (-c*(n:ℝ)) := by
  let q := (1+p)/2
  have qpos : 0<q := by dsimp [q]; linarith
  have qlt : q<1 := by dsimp [q]; linarith
  have mpos : 0<m := zero_lt_one.trans hm
  have lm : 0<Real.log m := Real.log_pos hm
  have lq : Real.log q<0 := Real.log_neg qpos qlt
  let c := -Real.log q*a/(4*Real.log m)
  have cp : 0<c := div_pos (mul_pos (neg_pos.mpr lq) ha) (mul_pos (by norm_num) lm)
  refine ⟨c,cp,?_⟩
  have an : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have B : ∀ᶠ n : ℕ in atTop, max (4*Real.log m) (-2*Real.log x₀)  ≤  a*(n:ℝ) :=
    an.eventually (eventually_ge_atTop _)
  filter_upwards [B] with n hn
  let t := a*(n:ℝ)/(2*Real.log m)
  let k := ⌊t⌋₊
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have k_le : (k:ℝ) ≤ t := Nat.floor_le ht
  have k_gt : t < (k:ℝ)+1 := Nat.lt_floor_add_one t
  have klower : a*(n:ℝ)/(4*Real.log m)  ≤  (k:ℝ) := by
    have ht2 : 2 ≤ t := (le_div_iff₀ (by positivity)).mpr (by linarith [le_max_left (4*Real.log m) (-2*Real.log x₀) |>.trans hn])
    have hhalf : a*(n:ℝ)/(4*Real.log m)=t/2 := by dsimp [t]; ring
    rw [hhalf]; linarith
  have exn : Real.exp (-a*(n:ℝ)) ≤ x₀/m^k := by
    have hlog : -a*(n:ℝ) ≤ Real.log x₀-(k:ℝ)*Real.log m := by
      have H := mul_le_mul_of_nonneg_right k_le lm.le
      have E : t*Real.log m = a*(n:ℝ)/2 := by dsimp [t]; field_simp
      rw [E] at H
      linarith [le_max_right (4*Real.log m) (-2*Real.log x₀) |>.trans hn]
    calc
      _  ≤  Real.exp (Real.log x₀-(k:ℝ)*Real.log m) := Real.exp_le_exp.mpr hlog
      _ = _ := by rw [Real.exp_sub,Real.exp_log hx,Real.exp_nat_mul,Real.exp_log mpos]
  calc
    F (Real.exp (-a*(n:ℝ)))  ≤  F (x₀/m^k) := mono exn
    _  ≤  q^k := small_tail_iterate F mono m p x₀ hm hp hp1 hx hF hsmall rec k
    _ = Real.exp ((k:ℝ)*Real.log q) := by rw [Real.exp_nat_mul,Real.exp_log qpos]
    _  ≤  Real.exp (-c*(n:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have H := mul_le_mul_of_nonpos_right klower lq.le
      convert H using 1
      dsimp [c]
      ring

#print axioms small_tail_iterate
#print axioms small_tail_exp
end
end KiwiLean.S0012



/-! Deterministic charge bound for the backwards stationary GW spine.
The convolution expansion of an autoregressive sequence can visit a large
weight only when one of the inputs pays a logarithmic charge. -/
namespace KiwiLean.S0012
open Set Filter
open scoped BigOperators Topology Classical
noncomputable section

/-- The number of future offsets charged by an input of size x. -/
def charge (b A x : ℝ) : ℕ := if A<x then ⌈Real.log (x/A)/Real.log b⌉₊ else 0

theorem charge_offset {b A x : ℝ} (hb : 1<b) (hA : 0<A) (i : ℕ)
    (h : A*b^i<x) : i<charge b A x := by
  have bpos : 0<b:=zero_lt_one.trans hb
  have Ax : A<x := (le_mul_of_one_le_right hA.le (one_le_pow₀ hb.le)).trans_lt h
  have hm : b^i<x/A := (lt_div_iff₀ hA).mpr (by rwa [mul_comm])
  have hl := Real.strictMonoOn_log (by positivity : 0<b^i) (div_pos (hA.trans Ax) hA) hm
  rw [Real.log_pow] at hl
  have hdiv : (i:ℝ)<Real.log (x/A)/Real.log b := (lt_div_iff₀ (Real.log_pos hb)).mpr hl
  unfold charge
  simp only [Ax,ite_true]
  exact (Nat.lt_ceil).mpr hdiv

theorem charge_le_log {b A x : ℝ} (hb : 1<b) (hA : 0<A) (h : A<x) :
    (charge b A x : ℝ)  ≤  1+Real.log (x/A)/Real.log b := by
  simp only [charge,h,ite_true]
  have tpos : 0 ≤ Real.log (x/A)/Real.log b := div_nonneg (Real.log_nonneg ((one_le_div hA).mpr h.le)) (Real.log_pos hb).le
  exact (Nat.ceil_lt_add_one tpos).le.trans_eq (add_comm _ _)

/-- The deterministic input-charge estimate, independent of stationarity or
probability. `x` denotes the initial state and successive scaled innovations. -/
theorem spine_large_charge (x : ℕ→ℝ) (W : ℕ→ℝ) (m b R : ℝ)
    (hm : 1<m) (hb : 1<b) (hbm : b<m) (hR : 0<R)
    (_hx : ∀ j,0 ≤ x j) (hW : ∀ i, W i=∑ j∈Finset.range (i+1), x j/m^(i-j))
    (i : ℕ) (hi : R<W i) :
    ∃ j  ≤  i, i-j<charge b ((1-b/m)*R) (x j) := by
  let r := b/m
  let A := (1-r)*R
  have mp : 0<m := zero_lt_one.trans hm
  have rp : 0<r := div_pos (zero_lt_one.trans hb) mp
  have rl : r<1 := (div_lt_one mp).mpr hbm
  have Ap : 0<A:=mul_pos (sub_pos.mpr rl) hR
  by_contra H
  push Not at H
  have Hx (j : ℕ) (hj : j ≤ i) : x j ≤ A*b^(i-j) := by
    by_contra! h
    exact (H j hj).not_gt (charge_offset hb Ap _ h)
  have sum_bound : W i  ≤  A*∑ h∈Finset.range (i+1), r^h := by
    rw [hW i,Finset.mul_sum]
    calc
      _  ≤  ∑ j∈Finset.range (i+1), (A*b^(i-j))/m^(i-j) := by
        apply Finset.sum_le_sum
        intro j hj
        exact div_le_div_of_nonneg_right (Hx j (by simpa using hj)) (by positivity)
      _ = ∑ j∈Finset.range (i+1), A*r^(i-j) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [r]; rw [div_pow]; ring
      _ = _ := by
        simpa using Finset.sum_range_reflect (fun h => A*r^h) (i+1)
  have hs : ∑ h∈Finset.range (i+1), r^h  ≤  1/(1-r) := by
    have H := (summable_geometric_of_lt_one rp.le rl).sum_le_tsum (Finset.range (i+1)) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one rp.le rl] at H
    simpa [one_div] using H
  have eqR : A*(1/(1-r))=R := by dsimp [A]; field_simp [show 1-r≠0 by linarith]
  exact hi.not_ge (sum_bound.trans ((mul_le_mul_of_nonneg_left hs Ap.le).trans_eq eqR))

#print axioms charge_offset
#print axioms charge_le_log
#print axioms spine_large_charge
end
end KiwiLean.S0012



/-! Count large backwards-spine states by the total logarithmic charges of
independent inputs. -/
namespace KiwiLean.S0012
open scoped Classical BigOperators
noncomputable section

/-- A deterministic covering by charge intervals. -/
theorem charged_count (W : ℕ→ℝ) (J : ℕ→ℕ) (R : ℝ) (n : ℕ)
    (h : ∀ i < n, R<W i → ∃ j  ≤  i, i-j<J j) :
    ((Finset.range n).filter fun i => R<W i).card  ≤  ∑ j∈Finset.range n, J j := by
  let C (j : ℕ) := (Finset.range n).filter fun i => j ≤ i ∧ i-j<J j
  have sub : (Finset.range n).filter (fun i => R<W i) ⊆ (Finset.range n).biUnion C := by
    intro i hi
    obtain ⟨hn,hW⟩:=Finset.mem_filter.mp hi
    have hin := Finset.mem_range.mp hn
    obtain ⟨j,hji,hJ⟩ := h i hin hW
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (hji.trans_lt hin),Finset.mem_filter.mpr ⟨hn,hji,hJ⟩⟩
  have cardC (j : ℕ) : (C j).card ≤ J j := by
    rw [← Finset.card_range (J j)]
    apply Finset.card_le_card_of_injOn (fun i : ℕ => i-j)
    · intro i hi
      have H := (Finset.mem_filter.mp hi).2.2
      exact Finset.mem_range.mpr H
    · intro a ha b hb he
      have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      change a-j=b-j at he
      omega
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => cardC j))

/-- Explicit count bound for the actual autoregressive expansion. -/
theorem spine_charge_total (x W : ℕ→ℝ) (m b R : ℝ) (hm : 1<m) (hb : 1<b)
    (hbm : b<m) (hR : 0<R) (hx : ∀ j,0 ≤ x j)
    (hW : ∀ i, W i=∑ j∈Finset.range (i+1), x j/m^(i-j)) (n : ℕ) :
    ((Finset.range n).filter fun i => R<W i).card  ≤  ∑ j∈Finset.range n, charge b ((1-b/m)*R) (x j) := by
  apply charged_count
  intro i _ hi
  exact spine_large_charge x W m b R hm hb hbm hR hx hW i hi

#print axioms charged_count
#print axioms spine_charge_total
end
end KiwiLean.S0012

