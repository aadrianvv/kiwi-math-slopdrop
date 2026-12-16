import KiwiLean.R552.MesoscopicTail
import KiwiLean.R552.JointVacancies

/-! # The mesoscopic derivative controls original triangles

Every ordered triangle of the original graph survives whenever its
three vertices are jointly free. These three-point probabilities use
the exact conditional law, not independent vacancy events.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def orderedTriangleTally (f : Finset V → ℝ) : ℝ :=
  ∑ u : V, ∑ v ∈ G.neighborFinset u, ∑ w ∈ (G.neighborFinset v).erase u,
    if G.Adj u w then f {u,v,w} else 0

theorem orderedFreeTriangles_eq_test (M : Finset (Sym2 V)) :
    orderedFreeTriangles G M = orderedTriangleTally G (fun A => freeTest A M) := by
  have H (u : V) : freeNeighbors G M u = (G.neighborFinset u).filter (· ∈ free M) := by
    ext v
    simp only [mem_freeNeighbors,Finset.mem_filter,SimpleGraph.mem_neighborFinset,and_comm]
  have HE (u v : V) : (freeNeighbors G M v).erase u =
      ((G.neighborFinset v).erase u).filter (· ∈ free M) := by
    rw [H]
    ext w
    simp only [Finset.mem_erase,Finset.mem_filter,and_assoc]
  have hf : (Finset.univ : Finset V).filter (· ∈ free M) = free M := by ext; simp
  unfold orderedFreeTriangles orderedTriangleTally
  nth_rw 1 [← hf]
  simp_rw [HE,H,Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ free M
  · simp only [hu,ite_true]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ free M
    · simp only [hv,ite_true]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w ∈ free M <;> by_cases he : G.Adj u w <;>
        simp [freeTest,Finset.insert_subset_iff,hu,hv,hw,he]
    · simp only [hv,ite_false]
      symm
      exact Finset.sum_eq_zero fun w _ => by
        by_cases he : G.Adj u w <;> simp [freeTest,Finset.insert_subset_iff,hv,he]
  · simp only [hu,ite_false]
    symm
    exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => by
      by_cases he : G.Adj u w <;> simp [freeTest,Finset.insert_subset_iff,hu,he]

theorem orderedFreeTriangles_empty_eq :
    orderedFreeTriangles G ∅ = orderedTriangleTally G (fun _ => 1) := by
  rw [orderedFreeTriangles_eq_test]
  have H : (fun A : Finset V => freeTest A (∅ : Finset (Sym2 V))) = fun _ => 1 := by
    funext A
    simp [freeTest,free]
  rw [H]

theorem gibbsMean_orderedFreeTriangles_eq (x : ℝ) :
    gibbsMean G x (orderedFreeTriangles G) = orderedTriangleTally G (freeProbability G x) := by
  have H : orderedFreeTriangles G = fun M => orderedTriangleTally G (fun A => freeTest A M) :=
    funext (orderedFreeTriangles_eq_test G)
  rw [H]
  simp only [orderedTriangleTally,gibbsMean_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => ?_
  by_cases h : G.Adj u w
  · simp only [h,ite_true,freeProbability]
  · simp [h,gibbsMean]

theorem gibbsMean_orderedFreeTriangles_ge {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    {x θ : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24)
    (hθ : 0 < θ) (hθU : θ ≤ 1/4) (hscale : x*d*θ^2 = 1) :
    (θ/2)^3 * orderedFreeTriangles G ∅ ≤ gibbsMean G x (orderedFreeTriangles G) := by
  rw [orderedFreeTriangles_empty_eq,gibbsMean_orderedFreeTriangles_eq]
  unfold orderedTriangleTally
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
    Finset.sum_le_sum fun w hw => ?_
  by_cases h : G.Adj u w
  · simp only [h,ite_true,mul_one]
    have huv := ((G.mem_neighborFinset _ _).mp hv).ne
    have hvw := ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hw)).ne
    have hcard : ({u,v,w} : Finset V).card = 3 := by simp [huv,hvw,h.ne]
    simpa only [avoidVertices_empty,hcard] using
      (jointVacancy_after_small_deletion G hreg hd hx hxU hθ hθU hscale ∅ {u,v,w}
        (by simp) (by simp [hcard])).1
  · simp [h]

theorem mesoscopic_original_triangles_le {q D : ℕ} (hq : 0 < q)
    (hn : Fintype.card V = 2*q*(D+1)) (hreg : G.IsRegularOfDegree (D+1))
    {x τ : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24)
    (hτ : 0 < τ) (hτU : τ/((D:ℝ)+1) ≤ 1/4) (hm : x*τ^2 = ((D:ℝ)+1))
    (k : ℕ) (hk : (k:ℝ) ≤ τ) :
    ((τ/((D:ℝ)+1))/2)^3*orderedFreeTriangles G ∅ ≤
      (7200*τ^3)*(x*deriv (logDiscrepancy G q (D+1)) x) +
        2*(Fintype.card V:ℝ)^2*((D:ℝ)+1)^3*(3/7:ℝ)^k := by
  let d : ℝ := ((D:ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hscale0 := vacancy_scale_from_tau hd (hm : x*τ^2 = d)
  have hscale : x*(↑(D+1):ℝ)*(τ/d)^2 = 1 := by simpa only [Nat.cast_add,Nat.cast_one,d] using hscale0
  have hT := gibbsMean_orderedFreeTriangles_ge G hreg (Nat.zero_lt_succ D) hx hxU
    (div_pos hτ hd) (hτU : τ/d ≤ 1/4) hscale
  have hS0 : 0 ≤ gibbsMean G x (freeDegreeSquare G) := by
    apply gibbsMean_nonneg G hx.le
    intro M
    unfold freeDegreeSquare freeEdgeSum
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun v _ => sq_nonneg _)
  have hE := mesoscopic_derivative_with_error G hq hn hreg hx hxU hτ hτU hm k hk
  rw [one_div,mul_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hE
  rw [show (degreeTriangleObservable G) = (fun M => freeDegreeSquare G M + orderedFreeTriangles G M)
    from rfl,gibbsMean_add] at hE
  change (τ/d/2)^3 * orderedFreeTriangles G ∅ ≤ _
  linarith only [hT,hE,hS0]

#print axioms mesoscopic_original_triangles_le

end KiwiLean.R552
