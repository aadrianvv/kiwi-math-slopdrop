import KiwiLean.R404.Dec23PolynomialFloor
import Mathlib.Analysis.SpecialFunctions.Log.Base
/-! Multiplicative-block mass and the genuine animal gluing law suffice
for a quasi-polynomial floor, without a local Fourier estimate, a
derivative bound or an additive-basis black box. -/
noncomputable section
open Real Filter
open scoped Topology
namespace KiwiLean.R404.IntervalSmoothing

/-- At each dyadic scale use at most 2M copies of one available good
size, then recurse only on the ordinary integer remainder. -/
theorem dyadic_size_allocation {M S:ℕ} (_mp:0<M) (sp:0<S) {G:ℕ→Prop} (one:G 1)
    (block:∀N:ℕ,S≤N→∃a:ℕ,N≤a ∧ a≤M*N ∧ G a) (k n:ℕ) (cap:n<M*(S*2^k)) :
    ∃l:List ℕ,l.sum=n ∧ l.length≤M*S+(2*M)*k ∧ ∀x∈l,0<x ∧ G x := by
  induction k generalizing n with
  | zero =>
    refine ⟨List.replicate n 1,by simp,by simpa using cap.le,?_⟩
    intro x h
    obtain rfl : x=1 := List.eq_of_mem_replicate h
    exact ⟨by decide,one⟩
  | succ k ih =>
    let N := S*2^k
    have sn:S≤N := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨a,na,am,good⟩:=block N sn
    have ap : 0<a := (sp.trans_le sn).trans_le na
    have small : n%a<M*(S*2^k) := (Nat.mod_lt _ ap).trans_le am
    obtain ⟨r,sum,sz,parts⟩ := ih _ small
    have cap':n<(2*M)*N := by
      calc n < M*(S*2^(k+1)) := cap
           _ = (2*M)*N := by dsimp only [N];rw [pow_succ];ring
    have copies : n/a≤2*M := by
      exact ((Nat.div_lt_iff_lt_mul ap).2 (cap'.trans_le (Nat.mul_le_mul_left _ na))).le
    refine ⟨List.replicate (n/a) a ++ r,?_,?_,?_⟩
    · simp only [List.sum_append,List.sum_replicate,sum,nsmul_eq_mul]
      exact Nat.div_add_mod' n a
    · simp only [List.length_append,List.length_replicate,Nat.mul_succ]
      omega
    · intro x h
      rcases List.mem_append.mp h with hh|hh
      · obtain rfl : x=a := List.eq_of_mem_replicate hh
        exact ⟨ap,good⟩
      · exact parts x hh

theorem quasipolynomial_floor {q:ℕ→ℝ} (q0:∀n,0≤q n) (q1:0<q 1)
    (glue:∀a b:ℕ,0<a→0<b→q a*q b≤(b:ℝ)*q (a+b))
    {ρ δ:ℝ} (ρ0:0≤ρ) (δp:0<δ) {M:ℕ} (mp:0<M)
    (block:∀ᶠ N:ℕ in atTop,∃a:ℕ,N≤a ∧ a≤M*N ∧ δ*(a:ℝ)^(-ρ)≤q a) :
    ∃K:ℝ,0<K ∧ ∀ᶠ n:ℕ in atTop,exp (-K*(log (n:ℝ))^2)≤q n := by
  obtain ⟨S₀,avail⟩ := eventually_atTop.1 block
  let S:=max 1 S₀
  let d:=min (q 1) δ
  have sp:0<S:=le_max_left 1 _
  have dp:0<d:=lt_min q1 δp
  let G (a:ℕ) := d*(a:ℝ)^(-ρ)≤q a
  have one:G 1 := by simpa only [G,Nat.cast_one,Real.one_rpow,mul_one] using (min_le_left (q 1) δ)
  have pick (N:ℕ) (ok:S≤N):∃a:ℕ,N≤a ∧ a≤M*N ∧ G a := by
    obtain ⟨a,na,ma,mass⟩:=avail N ((le_max_right _ _).trans ok)
    exact ⟨a,na,ma,(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans mass⟩
  let A:ℝ:=(M:ℝ)*(S:ℝ)+2*M+(2*M)/log 2
  have logpos:0<log 2:=Real.log_pos (by norm_num)
  have mp':0<(M:ℝ):=by exact_mod_cast mp
  have Ap:0<A:=by dsimp only [A];positivity
  let K := (ρ+2)*A
  refine ⟨K,mul_pos (by linarith) Ap,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/d:ℝ)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1:ℝ))] with n np huge loglarge
  change (1:ℝ)/d≤n at huge
  change 1≤log (n:ℝ) at loglarge
  have np':0<(n:ℝ):=by exact_mod_cast np
  let k:=Nat.log 2 n
  have cap:n<M*(S*2^(k+1)) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1<2) _).trans_le ?_
    dsimp [k]; exact (Nat.le_mul_of_pos_left _ sp).trans (Nat.le_mul_of_pos_left _ mp)
  obtain ⟨l,sum,sz,parts⟩:=dyadic_size_allocation mp sp one pick (k+1) n cap
  have has:l≠[] := by rintro rfl;simp at sum;omega
  have leelem(x:ℕ)(hx:x∈l):x≤n:=sum ▸ List.le_sum_of_mem hx
  let u := (n:ℝ)^(-(ρ+2))
  have up : 0≤u := Real.rpow_nonneg np'.le _
  have each (x:ℕ) (hx:x∈l):0<x ∧ (n:ℝ)*u≤q x := by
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
    have dd:1≤(n:ℝ)*d := (div_le_iff₀ dp).mp huge
    linarith only [dd,show d*(n:ℝ)=(n:ℝ)*d by ring]
  have low:=list_lower q0 glue np up has sum.le each
  rw [sum] at low
  have ks:(k:ℝ)≤log (n:ℝ)/log 2 := by
    apply (le_div_iff₀ logpos).2
    have pw:(2:ℝ)^k≤n := by exact_mod_cast Nat.pow_log_le_self 2 np.ne'
    have h:=Real.log_le_log (by positivity) pw
    rwa [Real.log_pow] at h
  have ls:(l.length:ℝ)≤A*log (n:ℝ) := by
    have sz':(l.length:ℝ)≤(M:ℝ)*S+(2*M)*((k:ℝ)+1) := by exact_mod_cast sz
    have kk: (2*(M:ℝ))*(k:ℝ)≤(2*(M:ℝ))/log 2*log (n:ℝ) :=
      (mul_le_mul_of_nonneg_left ks (by positivity)).trans_eq (by ring)
    have base := mul_le_mul_of_nonneg_left loglarge (show 0≤(M:ℝ)*S+2*M by positivity)
    dsimp only [A];linarith only [sz',kk,base]
  apply le_trans _ low
  dsimp only [u]
  rw [Real.rpow_def_of_pos np',←Real.exp_nat_mul,Real.exp_le_exp]
  dsimp only [K]
  have main:=mul_le_mul_of_nonneg_right ls (mul_nonneg (show 0≤ρ+2 by linarith) (Real.log_natCast_nonneg n))
  nlinarith only [main]

#print axioms dyadic_size_allocation
#print axioms quasipolynomial_floor
end KiwiLean.R404.IntervalSmoothing
