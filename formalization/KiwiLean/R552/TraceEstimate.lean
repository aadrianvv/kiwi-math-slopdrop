import KiwiLean.R552.CodegreeTrace
import KiwiLean.R552.DegreeSwitch
import KiwiLean.R552.TriangleTransfer

/-!
# Quantitative ABSOLUTE §2 at a mesoscopic activity

All constants are explicit. In particular no rate of convergence to the
small-slack regime is assumed by this estimate. The two vacancy bounds
and the actual expectation in §1 are the inputs for the next limit.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ}

theorem trace_bound (hr : G.IsRegularOfDegree d) :
    (d:ℝ) * deficit G d ≤
      totalRestricted G + 24 * (Fintype.card V : ℝ)^3 * d + (d:ℝ)^2 * triangles G := by
  refine (codegree_trace G hr).trans (add_le_add ?_ le_rfl)
  have he := sum_le_sum (s := univ) (fun u _ => sum_le_sum
    (s := G.neighborFinset u) fun v _ => discrepancy_le G u v)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree,
    hr.degree_eq,card_univ] at he
  unfold totalDiscrepancy totalRestricted
  convert he using 1
  ring

private lemma scaled {d τ x n r t z e f : ℝ} (hd : 0 < d) (ht : 0 < τ)
    (hx : x * τ^2 = d)
    (hc : d*r ≤ z + 24*n^3*d + d^2*t)
    (hz : x*(τ / (2*d))^5*z ≤ 96*n*e)
    (hf : (τ / (2*d))^3*t ≤ f) :
    r / d^4 + t / d^3 ≤
      3072 * (n/d) * (e/τ^3) + 24 * (n/d)^3 / d + 16*(f/τ^3) := by
  have he : z / d^5 ≤ 3072 * (n/d) * (e/τ^3) := by
    rw [show x = d / τ^2 from (eq_div_iff (by positivity)).mpr hx] at hz
    field_simp at hz ⊢
    linarith
  have ht' : t / d^3 ≤ 8*(f/τ^3) := by
    field_simp at hf ⊢
    linarith
  have hr : r / d^4 ≤ z / d^5 + 24 * (n/d)^3 / d + t / d^3 := by
    field_simp
    linarith
  linarith

lemma degreeSquare_nonneg (M : Finset (Sym2 V)) : 0 ≤ freeDegreeSquare G M := by
  unfold freeDegreeSquare freeEdgeSum
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma orderedTriangles_nonneg (M : Finset (Sym2 V)) : 0 ≤ orderedFreeTriangles G M := by
  unfold orderedFreeTriangles
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

def localEnergy (x : ℝ) : ℝ :=
  gibbsMean G x (fun M => freeDegreeSquare G M + orderedFreeTriangles G M)

theorem trace_estimate (hr : G.IsRegularOfDegree d) (hd : 0 < d)
    {τ x : ℝ} (ht : 0 < τ) (hx : 0 ≤ x) (hscale : x * τ^2 = d)
    (h5 : ∀ A : Finset V, A.card ≤ 5 → (τ / (2*d))^5 ≤ freeProbability G x A)
    (h3 : ∀ A : Finset V, A.card ≤ 3 → (τ / (2*d))^3 ≤ freeProbability G x A) :
    deficit G d / (d:ℝ)^4 + triangles G / (d:ℝ)^3 ≤
      (3072 * (Fintype.card V / (d:ℝ)) + 16) * (localEnergy G x / τ^3) +
        24 * (Fintype.card V / (d:ℝ))^3 / (d:ℝ) := by
  have h := scaled (by exact_mod_cast hd) ht hscale (trace_bound G hr)
    (total_switch G hx h5) (triangle_transfer G h3)
  refine h.trans ?_
  rw [localEnergy,mean_add,add_div]
  have he : 0 ≤ gibbsMean G x (freeDegreeSquare G) :=
    gibbsMean_nonneg G hx fun M => degreeSquare_nonneg G M.1
  have hf : 0 ≤ gibbsMean G x (orderedFreeTriangles G) :=
    gibbsMean_nonneg G hx fun M => orderedTriangles_nonneg G M.1
  linarith [show 0 ≤ gibbsMean G x (freeDegreeSquare G)/τ^3 by positivity,
    show 0 ≤ (Fintype.card V / (d:ℝ))*(gibbsMean G x (orderedFreeTriangles G)/τ^3) by positivity]

#print axioms trace_bound
#print axioms trace_estimate
end KiwiLean.R552.Switch
