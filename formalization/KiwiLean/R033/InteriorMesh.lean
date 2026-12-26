import KiwiLean.R033.InteriorRowMoment
import KiwiLean.R033.ContinuumBaseline
import KiwiLean.R033.ProjectedBlockSum

/-! Place the ordinary error charges on their true logarithmic mesh.
The endpoint may cut through the last cell at an arbitrary position. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem interior_log_start (i : ℕ) : log (actualStart i) = log 2 + i * log 2 := by
  rw [actualStart,log_mul (by norm_num) (by positivity),log_pow]

theorem interior_mesh {p : ℝ} (pp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℕ}, 2 ≤ h →
      let N := prefixCover h
      let c := log ((h:ℝ)+2)
      ∀ t ∈ Set.Icc (log 2) c,
      (∑ i ∈ range N, transferLevel p N i * blockProfile (log (actualStart i)) t)
        + (1 + ∑ i ∈ range N, transferLevel p N i) * blockProfile c t
      ≤ C / (1 + min (t-log 2) (c-t))^p := by
  obtain ⟨C,cn,price⟩ := continuum_physical_baseline pp (Real.log_pos one_lt_two)
    (by norm_num : (0:ℝ)<9/10) (by norm_num)
  refine ⟨C,cn,?_⟩
  intro h wh N c t ht
  have large : h ≤ firstDyadSite N := prefixCover_large h
  have np : 0 < N := by
    by_contra! e
    rw [show N = 0 by omega] at large
    simp [firstDyadSite] at large
    omega
  have start : log 2 + ((N-1:ℕ):ℝ)*log 2 ≤ c := by
    rw [←interior_log_start]
    exact log_le_log (actualStart_pos _) (actualStart_cover_lt (show N-1 < N by omega)).le
  have final : c ≤ log 2 + (N:ℝ)*log 2 := by
    rw [←interior_log_start,actualStart_eq]
    exact log_le_log (by positivity) (add_le_add_left (by exact_mod_cast large) 2)
  have eql : transferLevel p N = baselineLevel p (9/10) N := by
    funext i
    rw [transferLevel,baselineLevel,rpow_neg (by positivity : 0 ≤ (i:ℝ)+1),one_div]
  simp_rw [eql,interior_log_start]
  exact price np start final ht.1 ht.2

theorem interior_charge_bound (F : FBM (1/2)) {h : ℕ} {p D : ℝ} (dp : 0 < D)
    (L U : DyadicWorld F)
    (left : ∀ i < prefixCover h, interiorMark F h i L ≤ D * transferLevel p (prefixCover h) i)
    (right : ∀ i < prefixCover h, interiorMark F h i U ≤ D * transferLevel p (prefixCover h) i)
    {m : ℝ} (mid : m ≤ D) (t : ℝ) :
    let N := prefixCover h
    let R := (h:ℝ)+2
    (∑i∈range N,ownCharge F L i R t)+sqrt 2*m*blockProfile (log R) t+
    (∑i∈range N,oppositeCharge F U i R t) ≤
      2*sqrt 2*D*((∑ i ∈ range N, transferLevel p N i * blockProfile (log (actualStart i)) t)
        + (1 + ∑ i ∈ range N, transferLevel p N i) * blockProfile (log R) t) := by
  intro N R
  let K := 2*sqrt 2*D
  have pr (s : ℝ) : 0 ≤ blockProfile s t := by
    unfold blockProfile
    split <;> exact (exp_pos _).le
  have own : (∑i∈range N,ownCharge F L i R t) ≤
      K * ∑ i ∈ range N, transferLevel p N i * blockProfile (log (actualStart i)) t := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [ownCharge,←mul_assoc K]
    apply mul_le_mul_of_nonneg_right _ (pr _)
    apply (mul_le_mul_of_nonneg_left (left i (mem_range.mp hi)) (sqrt_nonneg 2)).trans
    unfold K
    have := transferLevel_pos p N i
    nlinarith only [show 0 ≤ sqrt 2*(D * transferLevel p N i) by positivity]
  have opp : (∑i∈range N,oppositeCharge F U i R t) ≤
      K * (∑ i ∈ range N, transferLevel p N i) * blockProfile (log R) t := by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right _ (pr _)
    refine (mul_le_mul_of_nonneg_left (right i (mem_range.mp hi))
      (by positivity : 0 ≤ 2*sqrt 2)).trans_eq ?_
    unfold K
    ring
  have middle : sqrt 2*m*blockProfile (log R) t ≤ K * blockProfile (log R) t := by
    apply mul_le_mul_of_nonneg_right _ (pr _)
    unfold K
    linarith only [mul_le_mul_of_nonneg_left mid (sqrt_nonneg 2),
      show 0 ≤ sqrt 2*D by positivity]
  exact (add_le_add (add_le_add own middle) opp).trans_eq (by unfold K; ring)

#print axioms interior_mesh
#print axioms interior_charge_bound
end KiwiLean.R033
