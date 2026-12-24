import KiwiLean.R552.MesoscopicLocalSlack
import KiwiLean.R552.VacancyFactorial

/-! # A finite, explicit error in the mesoscopic derivative estimate

Union bound the high-degree event, and use a crude polynomial bound
for the discarded triangle and mismatch observable. This is the
finite inequality behind ABSOLUTE (2).
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem freeDegree_eq_card_inter (M : Finset (Sym2 V)) (u : V) :
    freeDegree G M u = (G.neighborFinset u ∩ free M).card := by
  apply congrArg Finset.card
  ext v
  simp only [mem_freeNeighbors,Finset.mem_inter,SimpleGraph.mem_neighborFinset,and_comm]

def badDegreeIndicator (τ : ℝ) (M : Finset (Sym2 V)) : ℝ :=
  if goodFreeDegrees G τ M then 0 else 1

theorem badDegreeIndicator_tail {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    {x τ : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24)
    (hτ : 0 < τ) (hτU : τ/d ≤ 1/4) (hm : x*τ^2 = d)
    (k : ℕ) (hk : (k:ℝ) ≤ τ) :
    gibbsMean G x (badDegreeIndicator G τ) ≤ (Fintype.card V:ℝ)*(3/7:ℝ)^k := by
  let f (u : V) (M : Finset (Sym2 V)) : ℝ :=
    if 8*τ < ((G.neighborFinset u∩free M).card:ℝ) then 1 else 0
  have hf0 (u : V) (M : Finset (Sym2 V)) : 0 ≤ f u M := by dsimp [f]; split <;> norm_num
  have hpt (M : Matching G) : badDegreeIndicator G τ M.1 ≤ ∑ u : V, f u M.1 := by
    by_cases h : goodFreeDegrees G τ M.1
    · simp only [badDegreeIndicator,h,ite_true]
      exact Finset.sum_nonneg fun u _ => hf0 u M.1
    · obtain ⟨u,hu⟩ : ∃ u : V, 8*τ < (freeDegree G M.1 u:ℝ) := by
        simpa only [goodFreeDegrees,not_forall,not_le] using h
      rw [freeDegree_eq_card_inter] at hu
      have H : f u M.1 ≤ ∑ u : V, f u M.1 :=
        Finset.single_le_sum (f := fun u => f u M.1) (fun u _ => hf0 u M.1) (Finset.mem_univ _)
      simpa only [badDegreeIndicator,h,ite_false,f,hu,ite_true] using H
  have hB := gibbsMean_mono G hx.le (f := badDegreeIndicator G τ) (g := fun M => ∑ u : V, f u M) hpt
  rw [gibbsMean_sum] at hB
  refine hB.trans ?_
  calc
    _ ≤ ∑ _u : V, (3/7:ℝ)^k := Finset.sum_le_sum fun u _ =>
      vacancyCount_tail G hx.le hτ (G.neighborFinset u)
        (neighbor_vacancyMean_le G hreg hd hx hxU hτ hτU hm u) k hk
    _ = _ := by simp [nsmul_eq_mul]

theorem degreeTriangleObservable_le {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    (M : Finset (Sym2 V)) :
    degreeTriangleObservable G M ≤ 2*(Fintype.card V:ℝ)*(d:ℝ)^3 := by
  let n := (Fintype.card V:ℝ)
  let r (u : V) := freeDegree G M u
  have hF (u : V) : (r u:ℝ) ≤ d := by
    have H := (freeDegree_le G M u).trans_eq (hreg.degree_eq u)
    exact_mod_cast H
  have hF0 (u : V) : 0 ≤ (r u:ℝ) := Nat.cast_nonneg _
  have hn : ((free M).card:ℝ) ≤ n := by dsimp [n]; exact_mod_cast Finset.card_le_univ (free M)
  have hdR : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have H (u v : V) : ((r v:ℝ)-(r u:ℝ))^2 ≤ (d:ℝ)^2 := by
    rw [← sq_abs ((r v:ℝ)-(r u:ℝ))]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith only [hF u,hF v,hF0 u,hF0 v]
  have HS : freeDegreeSquare G M ≤ n*(d:ℝ)^3 := by
    have HS' : freeEdgeSum G M (fun u v => ((r v:ℝ)-(r u:ℝ))^2) ≤ n*(d:ℝ)^3 := by
      unfold freeEdgeSum
      calc
        _ ≤ ∑ _u ∈ free M, (d:ℝ)^3 := by
          refine Finset.sum_le_sum fun u _ => ?_
          calc
            _ ≤ ∑ _v ∈ freeNeighbors G M u, (d:ℝ)^2 := Finset.sum_le_sum fun v _ => H u v
            _ = (r u:ℝ)*(d:ℝ)^2 := by simp [nsmul_eq_mul,r,freeDegree]
            _ ≤ (d:ℝ)*(d:ℝ)^2 := mul_le_mul_of_nonneg_right (hF u) (sq_nonneg _)
            _ = _ := by ring
        _ = ((free M).card:ℝ)*(d:ℝ)^3 := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)
    have hS0 : 0 ≤ freeEdgeSum G M (fun u v => ((r v:ℝ)-(r u:ℝ))^2) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
    change (1/2:ℝ)*freeEdgeSum G M (fun u v => ((r v:ℝ)-(r u:ℝ))^2) ≤ _
    linarith only [HS',hS0]
  have HT : orderedFreeTriangles G M ≤ n*(d:ℝ)^2 := by
    unfold orderedFreeTriangles
    calc
      _ ≤ ∑ _u ∈ free M, (d:ℝ)^2 := by
        refine Finset.sum_le_sum fun u _ => ?_
        calc
          _ ≤ ∑ _v ∈ freeNeighbors G M u, (d:ℝ) := by
            refine Finset.sum_le_sum fun v _ => ?_
            calc
              _ ≤ ∑ _w ∈ (freeNeighbors G M v).erase u, (1:ℝ) :=
                Finset.sum_le_sum fun w _ => by split <;> norm_num
              _ = (((freeNeighbors G M v).erase u).card:ℝ) := by simp [nsmul_eq_mul]
              _ ≤ (r v:ℝ) := by exact_mod_cast Finset.card_erase_le
              _ ≤ _ := hF v
          _ = (r u:ℝ)*(d:ℝ) := by simp [nsmul_eq_mul,r,freeDegree]
          _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hF u) hdR
      _ = ((free M).card:ℝ)*(d:ℝ)^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  have HT' : n*(d:ℝ)^2 ≤ n*(d:ℝ)^3 := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [show (d:ℝ)^3 = (d:ℝ)^2*d by ring]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd1 (sq_nonneg (d:ℝ))
  change freeDegreeSquare G M + orderedFreeTriangles G M ≤ 2*n*(d:ℝ)^3
  linarith only [HS,HT,HT']

theorem mesoscopic_derivative_with_error {q D : ℕ} (hq : 0 < q)
    (hn : Fintype.card V = 2*q*(D+1)) (hreg : G.IsRegularOfDegree (D+1))
    {x τ : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24)
    (hτ : 0 < τ) (hτU : τ/((D:ℝ)+1) ≤ 1/4) (hm : x*τ^2 = ((D:ℝ)+1))
    (k : ℕ) (hk : (k:ℝ) ≤ τ) :
    (1/(7200*τ^3)) * (gibbsMean G x (degreeTriangleObservable G) -
        2*(Fintype.card V:ℝ)^2*((D:ℝ)+1)^3*(3/7:ℝ)^k) ≤
      x*deriv (logDiscrepancy G q (D+1)) x := by
  let B : ℝ := 2*(Fintype.card V:ℝ)*((D:ℝ)+1)^3
  have HB : 0 ≤ B := by dsimp [B]; positivity
  have hObs (M : Matching G) :
      degreeTriangleObservable G M.1 ≤ truncatedDegreeTriangle G τ M.1 +
        B * badDegreeIndicator G τ M.1 := by
    by_cases h : goodFreeDegrees G τ M.1
    · simp only [truncatedDegreeTriangle,badDegreeIndicator,h,ite_true,mul_zero,add_zero,le_refl]
    · simpa only [truncatedDegreeTriangle,badDegreeIndicator,h,ite_false,mul_one,zero_add,B,
        Nat.cast_succ] using degreeTriangleObservable_le G hreg (Nat.zero_lt_succ D) M.1
  have hObsE := gibbsMean_mono G hx.le (f := degreeTriangleObservable G)
    (g := fun M => truncatedDegreeTriangle G τ M + B * badDegreeIndicator G τ M) hObs
  rw [gibbsMean_add,gibbsMean_const_mul] at hObsE
  have hBad := badDegreeIndicator_tail G hreg (Nat.zero_lt_succ D) hx hxU hτ
    (by simpa only [Nat.cast_succ] using hτU)
    (by simpa only [Nat.cast_succ] using hm) k hk
  have hErr := mul_le_mul_of_nonneg_left hBad HB
  have HE : B*((Fintype.card V:ℝ)*(3/7:ℝ)^k) =
      2*(Fintype.card V:ℝ)^2*((D:ℝ)+1)^3*(3/7:ℝ)^k := by dsimp [B]; ring
  rw [HE] at hErr
  have hE : gibbsMean G x (degreeTriangleObservable G) -
      2*(Fintype.card V:ℝ)^2*((D:ℝ)+1)^3*(3/7:ℝ)^k ≤
      gibbsMean G x (truncatedDegreeTriangle G τ) := by linarith only [hObsE,hErr]
  exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans
    (mesoscopic_derivative_truncated G hq hn hreg hx hxU hτ hτU hm)

#print axioms mesoscopic_derivative_with_error

end KiwiLean.R552
