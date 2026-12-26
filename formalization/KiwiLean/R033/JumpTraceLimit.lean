import KiwiLean.R033.JumpBulk

/-! Normalized traces converge to return coefficients because only a bounded strip at either end sees a fixed boundary effect. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

open Matrix

def normalizedTrace (h : ℝ) (m n : ℕ) := Matrix.trace (jumpMatrix n h ^ m) / n

theorem jump_diag_eq (h : ℝ) (n m : ℕ) (i : Fin n) :
    (jumpMatrix n h ^ m) i i = localEntry ⟨n,i⟩ h m 0 :=
  (localEntry_eq ⟨n,i⟩ h m (k:=i) (add_zero _).symm).symm

theorem normalizedTrace_range {h : ℝ} (hp : 0 < h) (m n : ℕ) :
    normalizedTrace h m n ∈ Icc 0 (jumpCoeff h m 0) := by
  have bd (i : Fin n) : (jumpMatrix n h ^ m) i i ∈ Icc 0 (jumpCoeff h m 0) := by
    rw [jump_diag_eq]
    exact localEntry_range _ hp _ _
  rw [normalizedTrace,trace]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (bd i).1) (Nat.cast_nonneg _)
  by_cases hn : n = 0
  · subst n
    simpa using (jumpCoeff_range hp m 0).1
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  refine (Finset.sum_le_sum (fun i _ => (bd i).2)).trans_eq ?_
  simp [mul_comm]

theorem normalizedTrace_limit {h : ℝ} (hp : 0 < h) (m : ℕ) :
    Tendsto (normalizedTrace h m) atTop (𝓝 (jumpCoeff h m 0)) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun b hb => Eventually.of_forall fun n =>
    (normalizedTrace_range hp m n).2.trans_lt hb⟩
  intro b hb
  obtain ⟨a,ba,ac⟩ := exists_between hb
  obtain ⟨K,bound⟩ := eventually_atTop.1 (eventually_comap.mp
    ((jump_bulk_limit hp m 0).eventually (lt_mem_nhds ac)))
  have lim : Tendsto (fun n : ℕ => a - ((2*K:ℕ):ℝ)*a/n) atTop (𝓝 a) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=((2*K:ℕ):ℝ)*a)
      |>.div_atTop tendsto_natCast_atTop_atTop).const_sub a
  filter_upwards [lim.eventually (lt_mem_nhds ba),eventually_ge_atTop (2*K),
    eventually_gt_atTop 0] with n bn nk np
  let e : Fin (n-2*K) ↪ Fin n := ⟨fun j => ⟨j.val+K,by omega⟩,
    fun j k eq => by simp only [Fin.mk.injEq] at eq; omega⟩
  let S := Finset.univ.map e
  have large (j : Fin n) (hj : j ∈ S) : a ≤ (jumpMatrix n h ^ m) j j := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    rw [jump_diag_eq]
    have d : K ≤ jumpDepth ⟨n,e i⟩ := by
      change K ≤ min (i.val+K) (n-1-(i.val+K))
      omega
    exact le_of_lt (bound _ d _ rfl)
  have nn (j : Fin n) : 0 ≤ (jumpMatrix n h ^ m) j j := by
    rw [jump_diag_eq]
    exact (localEntry_range _ hp _ _).1
  have sm : ∑ _j ∈ S, a ≤ Matrix.trace (jumpMatrix n h ^ m) :=
    (Finset.sum_le_sum large).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) (fun j _ _ => nn j))
  simp only [S,Finset.sum_const,Finset.card_map,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub nk] at sm
  refine lt_of_lt_of_le bn ?_
  unfold normalizedTrace
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

#print axioms normalizedTrace_limit
end KiwiLean.R033
