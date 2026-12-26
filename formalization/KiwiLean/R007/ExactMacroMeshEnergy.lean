import KiwiLean.R007.GeometricRow
import Mathlib.Algebra.BigOperators.Intervals
/-! An all-cut grid error from a single quadratic slope energy. This
is the original minimum-weight profile, and does not need a path-space
CLT or maximal inequality. The bound is simultaneous for every pair
of endpoint positions, not a union bound over the grid. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Finset Filter Real Set
open scoped ENNReal

def cutRead {w:ℕ}(L k:ℕ)(v:Fin w→ℝ):ℝ:=∑i,(min k (L+i.val+1):ℕ)*v i
def slopeRead {w:ℕ}(L r:ℕ)(v:Fin w→ℝ):ℝ:=∑i,if r<L+i.val+1 then v i else 0
def slopeBill {w:ℕ}(L J:ℕ)(v:Fin w→ℝ):ℝ:=∑r∈range J,(slopeRead L r v)^2

theorem cut_read_prefix {w:ℕ}(L k:ℕ)(v:Fin w→ℝ):
    cutRead L k v=∑r∈range k,slopeRead L r v:=by
  unfold cutRead slopeRead
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [←sum_filter]
  have C:(range k).filter (fun r=>r<L+i.val+1)=range (min k (L+i.val+1)):=by
    ext j;simp [lt_min_iff]
  rw [C];simp

theorem cut_read_energy {w:ℕ}(L J:ℕ)(v:Fin w→ℝ){j k:ℕ}(jk:j≤k)(last:k≤J):
    (cutRead L k v-cutRead L j v)^2≤((k-j:ℕ):ℝ)*slopeBill L J v:=by
  rw [cut_read_prefix,cut_read_prefix,←sum_Ico_eq_sub _ jk]
  have H:=sum_mul_sq_le_sq_mul_sq (R:=ℝ) (Finset.Ico j k) (fun _=>1) (fun i=>slopeRead L i v)
  simp only [one_mul,one_pow,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one] at H
  exact H.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (fun r hr=>mem_range.mpr ((mem_Ico.mp hr).2.trans_le last)) (fun _ _ _=>sq_nonneg _)) (Nat.cast_nonneg _))

def meshBad {Ω:Type*}{w:ℕ}(V:Ω→Fin w→ℝ)(L J m:ℕ)(u:ℝ):Set Ω:=
  {z|∃j k:ℕ,j≤k ∧ k≤J ∧ k-j≤m ∧ u≤|cutRead L k (V z)-cutRead L j (V z)|}

theorem finite_mesh_price {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    {w:ℕ}(V:Ω→Fin w→ℝ)(L J m:ℕ){u A:ℝ}(up:0<u)
    (I:Integrable (fun z=>slopeBill L J (V z)) μ)
    (B:(∫z,slopeBill L J (V z) ∂μ)≤A):
    μ.real (meshBad V L J m u)≤(m:ℝ)*A/u^2:=by
  let G:=fun z=>(m:ℝ)*slopeBill L J (V z)
  have nn z:0≤slopeBill L J (V z):=sum_nonneg fun _ _=>sq_nonneg _
  have P:meshBad V L J m u⊆{z|u^2≤G z}:=by
    rintro z ⟨j,k,jk,K,mk,U⟩
    have H:=pow_le_pow_left₀ up.le U 2
    rw [sq_abs] at H
    exact (H.trans (cut_read_energy L J (V z) jk K)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast mk) (nn z))
  have A0:=mul_meas_ge_le_integral_of_nonneg (μ:=μ)
    (ae_of_all _ (fun z=>mul_nonneg (Nat.cast_nonneg m) (nn z))) (I.const_mul (m:ℝ)) (u^2)
  change _≤∫z,(m:ℝ)*slopeBill L J (V z) ∂μ at A0
  rw [integral_const_mul] at A0
  apply (le_div_iff₀ (sq_pos_of_pos up)).mpr
  rw [mul_comm]
  exact ((mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) P) (sq_nonneg u)).trans A0).trans
    (mul_le_mul_of_nonneg_left B (Nat.cast_nonneg m))

#print axioms cut_read_energy
#print axioms finite_mesh_price
end KiwiLean.R007.BlockFourier.MacroBridge
