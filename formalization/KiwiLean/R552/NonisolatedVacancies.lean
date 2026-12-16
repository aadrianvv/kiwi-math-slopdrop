import KiwiLean.R552.IsolatedVacancies
import KiwiLean.R552.GibbsConditioning
import KiwiLean.R552.MesoscopicTail

/-! # Exact incidence bound for nonisolated free vertices -/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def nonisolatedFreeTest (u : V) (M : Finset (Sym2 V)) : ℝ :=
  if u ∈ free M ∧ 0 < freeDegree G M u then 1 else 0

theorem gibbsMean_free_incidence (x : ℝ) (u : V) :
    gibbsMean G x (fun M => if u ∈ free M then (freeDegree G M u:ℝ) else 0) =
      ∑ v ∈ G.neighborFinset u, freeProbability G x {u,v} := by
  unfold freeProbability
  rw [← gibbsMean_sum]
  apply gibbsMean_congr
  intro M
  by_cases hu : u ∈ free M.1
  · simp only [hu,ite_true,freeTest_insert,freeTest_singleton,one_mul]
    rw [freeDegree_eq_card_inter,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    apply congrArg (fun A : Finset V => (A.card:ℝ))
    ext v
    simp only [Finset.mem_inter,Finset.mem_filter]
  · simp only [hu,ite_false,freeTest_insert,freeTest_singleton,zero_mul,Finset.sum_const_zero]

theorem gibbsMean_nonisolatedFree_le {x : ℝ} (hx : 0 < x) (u : V) :
    gibbsMean G x (nonisolatedFreeTest G u) ≤ 1/x := by
  have H := gibbsMean_mono G hx.le (f := nonisolatedFreeTest G u)
    (g := fun M => if u ∈ free M then (freeDegree G M u:ℝ) else 0) (by
      intro M
      by_cases h : u ∈ free M.1 ∧ 0 < freeDegree G M.1 u
      · have Hd : (1:ℝ) ≤ freeDegree G M.1 u := by exact_mod_cast h.2
        simpa only [nonisolatedFreeTest,h.1,h.2,true_and,ite_true] using Hd
      · simp only [nonisolatedFreeTest,h,ite_false]
        split <;> positivity)
  have he := freeProbability_vertex_split G hx.le u
  rw [← Finset.mul_sum] at he
  rw [gibbsMean_free_incidence] at H
  refine H.trans ?_
  apply (le_div_iff₀ hx).mpr
  rw [mul_comm]
  linarith only [he,freeProbability_nonneg G hx.le {u}]

omit [DecidableRel G.Adj] in
def weightedFreeCount (f : V → ℝ) (M : Finset (Sym2 V)) : ℝ :=
  ∑ v ∈ free M, f v

private theorem weightedFreeCount_pointwise {B : ℝ} {f : V → ℝ} (hB : ∀ v, f v ≤ B)
    (M : Finset (Sym2 V)) :
    weightedFreeCount f M ≤ B*isolatedFreeCount G M +
      ∑ v : V, f v*nonisolatedFreeTest G v M := by
  have HE : weightedFreeCount f M = ∑ v : V, (if v ∈ free M then f v else 0) := by
    rw [weightedFreeCount,← Finset.sum_filter,show Finset.univ.filter (· ∈ free M) = free M by ext; simp]
  have HI : isolatedFreeCount G M =
      ∑ v : V, (if v ∈ free M ∧ freeDegree G M v = 0 then (1:ℝ) else 0) := by
    rw [isolatedFreeCount,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    apply congrArg (fun A : Finset V => (A.card:ℝ))
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [HE,HI,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hu : v ∈ free M
  · by_cases hr : freeDegree G M v = 0
    · simpa only [nonisolatedFreeTest,hu,true_and,hr,ite_true,lt_self_iff_false,ite_false,
        mul_one,mul_zero,add_zero] using hB v
    · simp only [nonisolatedFreeTest,hu,true_and,hr,ite_true,Nat.pos_of_ne_zero hr,ite_false,
        mul_zero,mul_one,zero_add,le_refl]
  · simp only [nonisolatedFreeTest,hu,false_and,ite_false,mul_zero,add_zero,le_refl]

theorem gibbsMean_weightedFree_le {x B : ℝ} (hx : 0 < x) (f : V → ℝ)
    (h0 : ∀ v, 0 ≤ f v) (hB : ∀ v, f v ≤ B) :
    gibbsMean G x (weightedFreeCount f) ≤ (∑ v, f v)/x +
      B*gibbsMean G x (isolatedFreeCount G) := by
  have h := gibbsMean_mono G hx.le (f := weightedFreeCount f)
    (g := fun M => B*isolatedFreeCount G M + ∑ v : V, f v*nonisolatedFreeTest G v M)
    (fun M => weightedFreeCount_pointwise G hB M.1)
  simp only [gibbsMean_add,gibbsMean_const_mul,gibbsMean_sum] at h
  have hS : ∑ v : V, f v*gibbsMean G x (nonisolatedFreeTest G v) ≤ (∑ v, f v)/x := calc
    _ ≤ ∑ v : V, f v*(1/x) := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (gibbsMean_nonisolatedFree_le G hx v) (h0 v)
    _ = _ := by rw [← Finset.sum_mul,one_div,div_eq_mul_inv]
  linarith only [h,hS]

theorem vacancyMean_le_isolated {x : ℝ} (hx : 0 < x) (S : Finset V) :
    vacancyMean G x S ≤ (S.card:ℝ)/x + gibbsMean G x (isolatedFreeCount G) := by
  let f (v : V) : ℝ := if v ∈ S then 1 else 0
  have hf0 (v : V) : 0 ≤ f v := by dsimp [f]; split <;> norm_num
  have hf1 (v : V) : f v ≤ 1 := by dsimp [f]; split <;> norm_num
  have H := gibbsMean_weightedFree_le G hx f hf0 hf1
  have Hf : ∑ v : V, f v = (S.card:ℝ) := by
    simp only [f,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [show Finset.univ.filter (·∈S) = S by ext; simp]
  have E : weightedFreeCount f = vacancyCount S := by
    funext M
    simp only [weightedFreeCount,vacancyCount,freeTest_singleton,f,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one]
    apply congrArg (fun A : Finset V => (A.card:ℝ))
    ext v
    simp only [Finset.mem_filter,and_comm]
  rw [Hf,E,one_mul] at H
  exact H

#print axioms gibbsMean_weightedFree_le

end KiwiLean.R552
