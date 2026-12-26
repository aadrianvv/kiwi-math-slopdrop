import KiwiLean.S0009.Subdivide
import KiwiLean.S0009.TwinPrice
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Cover either half-line by intervals on which the hitting factor
has a geometric upper bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology
open scoped ENNReal

lemma geometric_cover {μ : Measure Word} [IsFiniteMeasure μ] {A : Set Word} (D : ℕ → Set Word)
    {r : ℝ} (p : 0 ≤ r) (b : ∀ i, μ.real (D i) ≤ r*(1/2)^i)
    (h : ∀ w ∈ A, ∃ i, w ∈ D i) : μ.real A ≤ 2*r := by
  let f (i : ℕ) := r*(1/2)^i
  have B : A ⊆ ⋃ i, D i := fun w hw => mem_iUnion.mpr (h w hw)
  have S : Summable f := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left _
  have E : μ A ≤ ∑' i : ℕ, ENNReal.ofReal (f i) := by
    apply ((measure_mono B).trans (measure_iUnion_le _)).trans
    apply ENNReal.tsum_le_tsum
    intro i
    exact (ofReal_measureReal (measure_ne_top μ (D i))).symm.trans_le (ENNReal.ofReal_le_ofReal (b i))
  have T : ∑' i, f i = 2*r := by
    unfold f
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold f;positivity) S,T] at E
  simpa only [measureReal_def,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top E

def shell (neg : Bool) (k N : ℕ) : ℤ :=
  if neg then -↑((k+1)*N) else ↑(k*N)

def half (neg : Bool) : Set ℤ := if neg then Iic 0 else Ici 0

lemma shell_segment (neg : Bool) (k N : ℕ) {z : ℤ} (h : z ∈ segment (shell neg k N) N) :
    z ∈ half neg ∧ k*N ≤ z.natAbs := by
  cases neg <;> simp only [half,shell,segment,mem_Icc,mem_Ici,mem_Iic,ite_true,
    Bool.false_eq_true,ite_false,Nat.succ_mul] at * <;> omega

lemma shell_cover {neg : Bool} {N : ℕ} (p : 0 < N) {z : ℤ} (h : z ∈ half neg) :
    ∃ k, z ∈ segment (shell neg k N) N := by
  let k := z.natAbs/N
  have H : k*N ≤ z.natAbs := Nat.div_mul_le_self _ _
  have U : z.natAbs < k*N+N := Nat.lt_div_mul_add p
  refine ⟨k,?_⟩
  cases neg <;> simp only [half,shell,segment,mem_Icc,mem_Ici,mem_Iic,ite_true,
    Bool.false_eq_true,ite_false,Nat.succ_mul] at * <;> omega

namespace Tilt
variable (V : Tilt)

lemma speed_r : V.speed ≤ 2*(1-V.r) := by
  have R := V.ru
  rw [speed,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr R.le) (sq_nonneg V.r),sq_nonneg (1-V.r)]

lemma shell_scale : ∃ N : ℕ, 0 < N ∧ N*V.speed ≤ 3 ∧ V.r^N ≤ 1/2 := by
  have S := V.speed_pos
  let N := ⌈2/V.speed⌉₊
  have T : 2 ≤ N*V.speed := (div_le_iff₀ S).mp (Nat.le_ceil _)
  refine ⟨N,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · have E : (N:ℝ) < 2/V.speed+1 := Nat.ceil_lt_add_one (by positivity)
    have H := (lt_div_iff₀ S).mp (show (N:ℝ)-1 < 2/V.speed by linarith)
    linarith [V.speed_lt]
  have F : V.r ≤ exp (V.r-1) := by linarith [add_one_le_exp (V.r-1)]
  apply (pow_le_pow_left₀ V.rp.le F N).trans
  rw [←Real.exp_nat_mul]
  have Q : (N:ℝ)*(V.r-1) ≤ -1 := by
    linarith [mul_le_mul_of_nonneg_left V.speed_r (Nat.cast_nonneg (α := ℝ) N)]
  apply (exp_le_exp.mpr Q).trans
  rw [exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])

lemma shell_corr {N k : ℕ} (p : V.r^N ≤ 1/2) {z : ℤ} (h : k*N ≤ z.natAbs) :
    V.corr z ≤ (1/2)^k := by
  apply (pow_le_pow_of_le_one V.rp.le V.ru.le h).trans
  rw [mul_comm,pow_mul]
  exact pow_le_pow_left₀ (pow_pos V.rp _).le p _

end Tilt
end KiwiLean.S0009
