import KiwiLean.S0012.SpineReverseTrajectory

/-! Charges of the actual terminal state plus side innovations, as both a
literal reverse vector and a recursive path sum. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def reverseChargeSum (w : Tree→ℝ) (m b A : ℝ) (T : Tree) : Address→ℕ
  | [] => charge b A (w T)
  | i::v => reverseChargeSum w m b A (below T [i]) v + charge b A (sideWeight w (T []) i (forest [] T)/m)

theorem reverseChargeSum_eq (w : Tree→ℝ) (m b A : ℝ) (T : Tree) (v : Address) :
    reverseChargeSum w m b A T v=∑ j∈Finset.range (v.length+1),charge b A ((reverseInputs w m T v).getD j 0) := by
  induction v generalizing T with
  | nil => simp [reverseChargeSum,reverseInputs]
  | cons i v ih =>
    rw [reverseChargeSum,ih]
    simp only [List.length_cons,reverseInputs]
    conv_rhs => rw [Finset.sum_range_succ]
    have H (j : ℕ) (hj : j∈Finset.range (v.length+1)) :
        charge b A (((reverseInputs w m (below T [i]) v)++[sideWeight w (T []) i (forest [] T)/m]).getD j 0)=
        charge b A ((reverseInputs w m (below T [i]) v).getD j 0) := by
      rw [List.getD_append _ _ _ _ (by simpa using Finset.mem_range.mp hj)]
    rw [Finset.sum_congr rfl H,List.getD_append_right _ _ _ _ (by simp)]
    simp

theorem reverseInputs_nonneg (w : Tree→ℝ) (hw : ∀ T,0≤w T) (m : ℝ) (hm : 0<m)
    (T : Tree) (v : Address) : ∀ x∈reverseInputs w m T v,0≤x := by
  induction v generalizing T with
  | nil => simp [reverseInputs,hw]
  | cons i v ih =>
    intro x hx
    rw [reverseInputs,List.mem_append] at hx
    rcases hx with hx|hx
    · exact ih _ x hx
    · simp only [List.mem_singleton] at hx
      rw [hx]
      exact div_nonneg (Finset.sum_nonneg fun j _=>hw _) hm.le

theorem reverseInputs_getD_nonneg (w : Tree→ℝ) (hw : ∀ T,0≤w T)
    (m : ℝ) (hm : 0<m) (T : Tree) (v : Address) (j : ℕ) :
    0≤(reverseInputs w m T v).getD j 0 := by
  let L := reverseInputs w m T v
  by_cases hj : j<L.length
  · change 0 ≤ L.getD j 0
    rw [List.getD_eq_get L 0 ⟨j,hj⟩]
    exact reverseInputs_nonneg w hw m hm T v _ (List.get_mem L ⟨j,hj⟩)
  · change 0 ≤ L.getD j 0
    rw [List.getD_eq_default L 0 (le_of_not_gt hj)]

theorem reversePath_high_count (w : Tree→ℝ) (hw : ∀ T,0≤w T) (m b R : ℝ)
    (hm : 1<m) (hb : 1<b) (hbm : b<m) (hR : 0<R) (T : Tree)
    (hSmooth : ∀ u,Legal T u→m*w (below T u)=
      ∑ i∈Finset.range (T u),w (below T (u++[i])))
    (v : Address) (hv : Legal T v) :
    ((Finset.range (v.length+1)).filter fun i=>R<(reverseWeights w T v).getD i 0).card ≤
      reverseChargeSum w m b ((1-b/m)*R) T v := by
  rw [reverseChargeSum_eq]
  exact finite_AR_high_count (fun j=>(reverseInputs w m T v).getD j 0)
    (fun j=>(reverseWeights w T v).getD j 0) m b R hm hb hbm hR
    (reverseInputs_getD_nonneg w hw m (zero_lt_one.trans hm) T v) v.length
    ((reverseWeights_zero w T v).trans (reverseInputs_zero w m T v).symm)
    (reverseTrajectory_rec w m (zero_lt_one.trans hm) T hSmooth v hv)

theorem chargePath_exp_eq (w : Tree→ℝ) (m b A θ : ℝ) (T : Tree) (v : Address) :
    ENNReal.ofReal (Real.exp (θ*(reverseChargeSum w m b A T v:ℝ))) =
      innovationPathProduct w (fun x=>ENNReal.ofReal (Real.exp (θ*(charge b A (x/m):ℝ)))) T v*
      ENNReal.ofReal (Real.exp (θ*(charge b A (w (below T v)):ℝ))) := by
  induction v generalizing T with
  | nil => simp [reverseChargeSum,innovationPathProduct]
  | cons i v ih =>
    rw [reverseChargeSum,Nat.cast_add,mul_add,Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _),ih,innovationPathProduct,below_below]
    ac_rfl

#print axioms reversePath_high_count
#print axioms chargePath_exp_eq
end
end KiwiLean.S0012
