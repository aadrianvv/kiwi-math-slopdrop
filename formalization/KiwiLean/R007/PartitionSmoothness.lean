import KiwiLean.R007.SparsePartCount
import KiwiLean.R007.DensePartCount
import Mathlib.Analysis.SpecificLimits.Basic
/-! An elementary, all-integer proof p(n)/p(n+1)→1. It uses no
Hardy–Ramanujan formula or log-concavity theorem. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open Filter Real
open scoped Topology
def total (n:ℕ):ℝ:=Nat.card (Nat.Partition n)
def missing (n:ℕ):ℝ:=Nat.card {p:Nat.Partition n // NoOne p}
theorem total_pos (n:ℕ):0<total n:=by
  unfold total
  exact_mod_cast (Nat.card_pos (α:=Nat.Partition n))

def divide (n K:ℕ) (u:{p:Nat.Partition n//NoOne p}):Poor n K⊕Rich n K:=
  if h:(support u.val).card≤K then Sum.inl ⟨u.val,h⟩
  else Sum.inr ⟨u.val,u.property,(Nat.le_of_lt (Nat.lt_of_not_ge h))⟩
def restore {n K:ℕ}:Poor n K⊕Rich n K→Nat.Partition n:=Sum.elim Subtype.val Subtype.val
theorem restore_divide (n K:ℕ) (u:{p:Nat.Partition n//NoOne p}):
    restore (divide n K u)=u.val:=by unfold divide;split <;>rfl
theorem small_cover (n K:ℕ):
    missing n ≤ (Nat.card (Poor n K):ℝ)+(Nat.card (Rich n K):ℝ):=by
  have I:Function.Injective (divide n K):=by
    intro x y he;apply Subtype.ext
    rw [←restore_divide n K x,←restore_divide n K y,he]
  have C:=Nat.card_le_card_of_injective _ I
  rw [Nat.card_sum] at C
  unfold missing
  exact_mod_cast C

theorem small_enough (n K:ℕ) (h:(4*K+2)*(4*K+3)≤n.sqrt):
    (Nat.card (Poor n K):ℝ)/total n≤1/((n.sqrt:ℝ)+1) := by
  let t:=n.sqrt+1
  have T:1≤t:=Nat.succ_le_succ (Nat.zero_le _)
  have degree:n+1≤t^2:=by
    exact Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have U:Nat.card (Poor n K)≤t^(4*K):=by
    apply (sparse_count n K).trans
    calc (n+1)^(2*K)≤(t^2)^(2*K):=Nat.pow_le_pow_left degree _
         _=t^(4*K):=by rw [←pow_mul];congr 1;omega
  have V:t^(4*K+2)≤Nat.card (Nat.Partition n):=
    dense_count (4*K+2) n h
  have Y:Nat.card (Poor n K)*t≤Nat.card (Nat.Partition n):=by
    calc _≤t^(4*K)*t:=Nat.mul_le_mul_right _ U
         _=t^(4*K+1):=(pow_succ _ _).symm
         _≤t^(4*K+2):=Nat.pow_le_pow_right T (by omega)
         _≤_:=V
  apply (div_le_div_iff₀ (total_pos n) (by positivity)).mpr
  change _≤1*(Nat.card (Nat.Partition n):ℝ)
  rw [one_mul]
  exact_mod_cast Y

theorem sqrt_diverges:Tendsto Nat.sqrt atTop atTop:=by
  apply tendsto_atTop.mpr;intro b
  filter_upwards [eventually_ge_atTop (b^2)] with n hn
  exact Nat.le_sqrt'.mpr hn

theorem missing_fraction_zero:Tendsto (fun n=>missing n/total n) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr;intro ε ep
  obtain ⟨K,hK⟩:=exists_nat_gt (2/ε)
  have kp:0<(K:ℝ):=(by positivity : 0<2/ε).trans hK
  have tt:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ) |>.comp sqrt_diverges
  have ee:(0:ℝ)<ε/2:=by positivity
  filter_upwards [sqrt_diverges.eventually_ge_atTop ((4*K+2)*(4*K+3)),tt.eventually (gt_mem_nhds ee)] with n hn sn
  have rich:(Nat.card (Rich n K):ℝ)/total n≤1/(K:ℝ):=by
    apply (div_le_div_iff₀ (total_pos n) kp).mpr
    rw [one_mul]
    unfold total
    exact_mod_cast rich_weight n K
  have U:=div_le_div_of_nonneg_right (small_cover n K) (total_pos n).le
  rw [add_div] at U
  have Y:=add_le_add (small_enough n K hn) rich
  have Z:1/(K:ℝ)<ε/2:=by
    apply (div_lt_iff₀ kp).mpr
    have H:2<(K:ℝ)*ε:=(div_lt_iff₀ ep).mp hK
    nlinarith only [H]
  change 1/((n.sqrt:ℝ)+1)<ε/2 at sn
  have A:0≤missing n / total n:=div_nonneg (Nat.cast_nonneg _) (total_pos n).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg A]
  linarith only [U,Y,sn,Z]

theorem adjacent_count_ratio :
    Tendsto (fun n=>total n/total (n+1)) atTop (𝓝 1):=by
  have H:=missing_fraction_zero.comp (tendsto_add_atTop_nat 1)
  have J: Tendsto (fun n:ℕ=>1-missing (n+1)/total (n+1)) atTop (𝓝 1):=by
    simpa only [Function.comp_apply,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub H
  apply J.congr';filter_upwards with n
  have E:missing (n+1)+total n=total (n+1):=by unfold missing total;exact_mod_cast one_split n
  field_simp [(total_pos (n+1)).ne']
  linarith only [E]
#print axioms adjacent_count_ratio
end KiwiLean.R007.PartitionSmooth
