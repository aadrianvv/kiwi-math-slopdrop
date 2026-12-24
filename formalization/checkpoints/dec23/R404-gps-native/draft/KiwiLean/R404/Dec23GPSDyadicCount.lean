import KiwiLean.R404.Dec23GPSActualFeeDefinitions
import Mathlib.Data.Nat.Log

/-! No continuous approximation is made to the shell cardinality.
The actual fixed middle annulus is partitioned by floor-log-two of
the integer max-distance of each site, and each true half-open shell
has at most 25·4^n sites, independently of the external scale. -/
noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def idx {S T : ℕ} (j : middleSites S T) := Nat.log 2 (latticeDist 0 j)
theorem idx_control {S T : ℕ} (j : middleSites S T) :
    2^idx j≤latticeDist 0 j ∧ latticeDist 0 j≤2*2^idx j := by
  have H := (finite_band 0 S T).mem_toFinset.mp j.prop
  have ne : latticeDist 0 j≠0 := by
    intro z;exact H.2 (show latticeDist 0 j≤S by omega)
  exact ⟨Nat.pow_log_le_self _ ne,(Nat.lt_pow_succ_log_self (by decide : 1<2) (latticeDist 0 j)).le.trans_eq
    (by rw [pow_succ,mul_comm];rfl)⟩

theorem dyadic_sum_on (S T : ℕ) (I : Finset ℕ) (member : ∀j:middleSites S T,idx j∈I)
    (f : ℕ→ℝ) (nn : ∀j,0≤f j) :
    (∑j : middleSites S T, f (idx j)) ≤ ∑n ∈ I, 25*4^n*f n := by
  let L:=middleSites S T
  let fiber (n : ℕ) := Finset.univ.filter (fun j : L => idx j=n)
  have size (n : ℕ) : ((fiber n).card:ℝ)≤25*4^n := by
    let B := (finite_boxAround 0 (2*2^n)).toFinset
    have estimate : (fiber n).card≤B.card := card_le_card_of_injOn Subtype.val
      (fun z hz => (finite_boxAround _ _).mem_toFinset.mpr (show latticeDist 0 z≤2*2^n by
        have h: idx z=n := (Finset.mem_filter.mp hz).2;simpa only [h] using (idx_control z).2))
      (fun _ _ _ _ h=>Subtype.ext h)
    have card : B.card=(2*(2*2^n)+1)^2 := by rw [←Set.ncard_coe_finset];simp [B,ncard_boxAround]
    rw [card] at estimate
    have en : ((fiber n).card:ℝ)≤(2*(2*(2:ℝ)^n)+1)^2 := by exact_mod_cast estimate
    have h : (1:ℝ)≤2^n := one_le_pow₀ (by norm_num)
    have E : (4:ℝ)^n=(2^n:ℝ)^2 := by rw [←pow_mul,mul_comm,pow_mul];norm_num
    rw [E]
    exact en.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show (0:ℝ)≤9*2^n+1 by positivity)])
  have he (j : L) : f (idx j)=∑n∈I,if idx j=n then f n else 0 := by
    simp [member j]
  calc
    (∑j : L,f (idx j)) = ∑n∈I,∑j:L,if idx j=n then f n else 0 := by
      conv_lhs => arg 2;intro j;rw [he j]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum (fun n _ => by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (size n) (nn n))
theorem dyadic_sum (S T J : ℕ) (large : T<2^J) (f : ℕ→ℝ) (nn : ∀j,0≤f j) :
    (∑j : middleSites S T,f (idx j))≤∑n ∈ range J,25*4^n*f n := by
  refine dyadic_sum_on S T (range J) (fun j => mem_range.mpr ?_) f nn
  have H : j.val∈band 0 S T := (finite_band 0 S T).mem_toFinset.mp j.prop
  exact Nat.log_lt_of_lt_pow (fun e => H.2 (show latticeDist 0 j≤S by omega)) ((show latticeDist 0 j≤T from H.1).trans_lt large)
#print axioms dyadic_sum
end KiwiLean.R404.Triangular.GPSLocal
