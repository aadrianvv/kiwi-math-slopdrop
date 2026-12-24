import KiwiLean.R404.Dec23QuasiPolynomialFloor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! A quadratic, rather than fixed-ratio, band of available sizes still
forces an exp(-O(sqrt(n) log(n))) pointwise floor. This is the regime
obtainable from ordinary rectangle crossing and a coarse closed circuit;
no arm exponent or conformal limit is needed. -/
noncomputable section
open Filter Real
open scoped Topology
namespace KiwiLean.R404.IntervalSmoothing
theorem quadratic_size_allocation {M S:ℕ} (_mp:0<M) (sp:0<S) {G:ℕ→Prop} (one:G 1)
    (block:∀N:ℕ,S ≤ N→∃a:ℕ,N ≤ a ∧ a ≤ M*N^2 ∧ G a) (k n:ℕ) (cap:n<M*(S*2^k)^2) :
    ∃l:List ℕ,l.sum=n ∧ l.length ≤ (M*S^2+4*M*S)*2^k ∧ ∀x∈l,0<x ∧ G x := by
  induction k generalizing n with
  | zero =>
    refine ⟨List.replicate n 1,by simp,?_,?_⟩
    · simp only [List.length_replicate,pow_zero,mul_one] at *;omega
    · intro x h
      obtain rfl : x=1 := List.eq_of_mem_replicate h
      exact ⟨by decide,one⟩
  | succ k ih =>
    let N := S*2^k
    have sn:S ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨a,na,am,good⟩:=block N sn
    have ap : 0<a := (sp.trans_le sn).trans_le na
    have small : n%a<M*(S*2^k)^2 := (Nat.mod_lt _ ap).trans_le am
    obtain ⟨r,sum,sz,parts⟩ := ih _ small
    have cap':n<(4*M*N)*N := by
      calc n < M*(S*2^(k+1))^2 := cap
           _ = (4*M*N)*N := by dsimp only [N];rw [pow_succ];ring
    have copies : n/a ≤ 4*M*N := by
      exact ((Nat.div_lt_iff_lt_mul ap).2 (cap'.trans_le (Nat.mul_le_mul_left _ na))).le
    refine ⟨List.replicate (n/a) a ++ r,?_,?_,?_⟩
    · simp only [List.sum_append,List.sum_replicate,sum,nsmul_eq_mul]
      exact Nat.div_add_mod' n a
    · simp only [List.length_append,List.length_replicate,pow_succ]
      calc n/a+r.length  ≤  4*M*N + (M*S^2+4*M*S)*2^k := Nat.add_le_add copies sz
           _  ≤  _ := by dsimp only [N];nlinarith only [Nat.zero_le (M*S^2*2^k)]
    · intro x h
      rcases List.mem_append.mp h with hh|hh
      · obtain rfl : x=a := List.eq_of_mem_replicate hh
        exact ⟨ap,good⟩
      · exact parts x hh

theorem root_log_floor {q:ℕ→ℝ} (q0:∀n,0 ≤ q n) (q1:0<q 1)
    (glue:∀a b:ℕ,0<a→0<b→q a*q b ≤ (b:ℝ)*q (a+b))
    {ρ δ:ℝ} (ρ0:0 ≤ ρ) (δp:0<δ) {M:ℕ} (mp:0<M)
    (block:∀ᶠ N:ℕ in atTop,∃a:ℕ,N ≤ a ∧ a ≤ M*N^2 ∧ δ*(a:ℝ)^(-ρ) ≤ q a) :
    ∃K:ℝ,0<K ∧ ∀ᶠ n:ℕ in atTop,exp (-K*sqrt (n:ℝ)*log (n:ℝ)) ≤ q n := by
  obtain ⟨S₀,avail⟩ := eventually_atTop.1 block
  let S:=max 1 S₀
  let d:=min (q 1) δ
  have sp:0<S:=le_max_left 1 _
  have dp:0<d:=lt_min q1 δp
  let G (a:ℕ) := d*(a:ℝ)^(-ρ) ≤ q a
  have one:G 1 := by simpa only [G,Nat.cast_one,Real.one_rpow,mul_one] using (min_le_left (q 1) δ)
  have pick (N:ℕ) (ok:S ≤ N):∃a:ℕ,N ≤ a ∧ a ≤ M*N^2 ∧ G a := by
    obtain ⟨a,na,ma,mass⟩:=avail N ((le_max_right _ _).trans ok)
    exact ⟨a,na,ma,(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans mass⟩
  let C:=M*S^2+4*M*S
  let A:ℝ:=2*(C:ℝ)
  have Cp:0<C:=by dsimp only [C];positivity
  have mp':0<(M:ℝ):=by exact_mod_cast mp
  have Ap:0<A:=by dsimp only [A];positivity
  let K := (ρ+2)*A
  refine ⟨K,mul_pos (by linarith) Ap,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/d:ℝ)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1:ℝ))] with n np huge loglarge
  change (1:ℝ)/d ≤ n at huge
  change 1 ≤ log (n:ℝ) at loglarge
  have np':0<(n:ℝ):=by exact_mod_cast np
  let k:=Nat.log 4 n
  have cap:n<M*(S*2^(k+1))^2 := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1<4) _).trans_le ?_
    have repr:4^(k+1)=(2^(k+1))^2 := by rw [←pow_mul,show (k+1)*2=2*(k+1) by ring,pow_mul];norm_num
    rw [repr,mul_pow]
    exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos sp)).trans (Nat.le_mul_of_pos_left _ mp)
  obtain ⟨l,sum,sz,parts⟩:=quadratic_size_allocation mp sp one pick (k+1) n cap
  have has:l≠[] := by rintro rfl;simp at sum;omega
  have leelem(x:ℕ)(hx:x∈l):x ≤ n:=sum ▸ List.le_sum_of_mem hx
  let u := (n:ℝ)^(-(ρ+2))
  have up : 0 ≤ u := Real.rpow_nonneg np'.le _
  have each (x:ℕ) (hx:x∈l):0<x ∧ (n:ℝ)*u ≤ q x := by
    obtain ⟨xp,hg⟩:=parts x hx
    refine ⟨xp,?_⟩
    have eq:(n:ℝ)*u=(n:ℝ)⁻¹*(n:ℝ)^(-ρ) := by
      calc _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(ρ+2)) := by rw [Real.rpow_one]
           _ = (n:ℝ)^(-(1:ℝ))*(n:ℝ)^(-ρ) := by rw [←Real.rpow_add np',←Real.rpow_add np'];congr 1;ring
           _ = _ := by rw [Real.rpow_neg_one]
    rw [eq]
    apply le_trans _ hg
    apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast xp) (by exact_mod_cast leelem x hx) (by linarith)) (Real.rpow_nonneg np'.le _) dp.le
    rw [inv_le_iff_one_le_mul₀ np']
    have dd:1 ≤ (n:ℝ)*d := (div_le_iff₀ dp).mp huge
    linarith only [dd,show d*(n:ℝ)=(n:ℝ)*d by ring]
  have low:=list_lower q0 glue np up has sum.le each
  rw [sum] at low
  have ks:((2:ℝ)^k)^2 ≤ (n:ℝ) := by
    have H:(4:ℝ)^k ≤ (n:ℝ):=by exact_mod_cast Nat.pow_log_le_self 4 np.ne'
    rw [←pow_mul,show k*2=2*k by ring,pow_mul];norm_num;exact H
  have root: (2:ℝ)^k ≤ sqrt (n:ℝ) := (Real.le_sqrt_of_sq_le ks)
  have ls:(l.length:ℝ) ≤ A*sqrt (n:ℝ) := by
    have sz':(l.length:ℝ) ≤ (C:ℝ)*2^(k+1) := by exact_mod_cast sz
    calc _  ≤  (C:ℝ)*2^(k+1) := sz'
         _ = A*2^k := by dsimp only [A];rw [pow_succ];ring
         _  ≤  A*sqrt (n:ℝ) := mul_le_mul_of_nonneg_left root Ap.le
  apply le_trans _ low
  dsimp only [u]
  rw [Real.rpow_def_of_pos np',←Real.exp_nat_mul,Real.exp_le_exp]
  dsimp only [K]
  have main:=mul_le_mul_of_nonneg_right ls (mul_nonneg (show 0 ≤ ρ+2 by linarith) (Real.log_natCast_nonneg n))
  nlinarith only [main]

#print axioms quadratic_size_allocation
#print axioms root_log_floor
end KiwiLean.R404.IntervalSmoothing
