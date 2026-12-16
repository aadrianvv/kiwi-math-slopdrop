import KiwiLean.R552.QuadraticGraphToggle
import KiwiLean.R552.QuadraticIntegration
import KiwiLean.R552.DegreeSwitch
import KiwiLean.R552.TriangleTransfer

/-! The matching discrepancy at low activity controls the literal total
two-edge toggle witness measure and triangle count on the input graph. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def lowToggleMass : ℝ :=
  (1/2:ℝ) * ∑ u, ∑ v ∈ G.neighborFinset u, matchingToggleWeight G {u,v} (Switch.sigma G u v)

theorem lowToggleMass_nonneg : 0 ≤ lowToggleMass G := by
  unfold lowToggleMass matchingToggleWeight
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq V] in
private theorem full_sigma_zero {d : ℕ} (hr : G.IsRegularOfDegree d) (u v : V) :
    (∑ a, Switch.sigma G u v a) = 0 := by
  unfold Switch.sigma
  rw [sum_sub_distrib,sum_boole,sum_boole]
  have h (z : V) : (univ.filter (G.Adj z)) = G.neighborFinset z := by ext; simp
  rw [h,h,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,hr.degree_eq,hr.degree_eq,sub_self]

private theorem covered_sigma {d : ℕ} (hr : G.IsRegularOfDegree d) (u v : V)
    (M : Finset (Sym2 V)) :
    (∑ a ∈ covered M, Switch.sigma G u v a) =
      (freeDegree G M v : ℝ) - (freeDegree G M u : ℝ) := by
  have hh := sum_sdiff (s₁ := covered M) (s₂ := univ)
    (subset_univ (covered M)) (f := Switch.sigma G u v)
  change (∑ a ∈ free M, Switch.sigma G u v a) +
      (∑ a ∈ covered M, Switch.sigma G u v a) = ∑ a, Switch.sigma G u v a at hh
  rw [show (∑ a ∈ free M, Switch.sigma G u v a) =
        Switch.vacantSum (Switch.sigma G u v) M by rfl,
      Switch.vacant_sigma,full_sigma_zero G hr] at hh
  linarith

theorem single_edge_toggle_energy {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d)
    {x : ℝ} (hx : 0 ≤ x) (hxd : x*d ≤ 1/6) (u v : V) :
    x*matchingToggleWeight G {u,v} (Switch.sigma G u v)/16 ≤
      gibbsMean G x (Switch.edgeTest G u v) := by
  have hdg : ∀ a, G.degree a ≤ d := fun a => (hr.degree_eq a).le
  have H := literal_reserved_toggle_energy G hd hx hdg hxd {u,v} (Switch.sigma G u v)
  simp_rw [covered_sigma G hr] at H
  change _ ≤ gibbsMean G x (Switch.edgeTest G u v) at H
  have hp := freeProbability_two_lower G hx hdg hxd (∅ : Finset V) u v
  rw [freeProbability_empty G hx] at hp
  change 1/2 ≤ freeProbability G x {u,v} at hp
  have hw : 0 ≤ matchingToggleWeight G {u,v} (Switch.sigma G u v) :=
    sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ H
  have h := mul_le_mul_of_nonneg_right hp (mul_nonneg hx hw)
  nlinarith only [h]

theorem total_edge_toggle_energy {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d)
    {x : ℝ} (hx : 0 ≤ x) (hxd : x*d ≤ 1/6) :
    x * lowToggleMass G / 16 ≤ gibbsMean G x (freeDegreeSquare G) := by
  have H := sum_le_sum fun u (_ : u ∈ univ) =>
    sum_le_sum fun v (_ : v ∈ G.neighborFinset u) => single_edge_toggle_energy G hd hr hx hxd u v
  simp_rw [← sum_div,← mul_sum,← gibbsMean_sum] at H
  rw [gibbsMean_congr G x (g := fun M => 2 * freeDegreeSquare G M)
    (fun M => Switch.edge_sum G M.1),gibbsMean_const_mul] at H
  unfold lowToggleMass
  linarith

theorem lowActivity_actual_energy {d : ℕ} (hd : 0 < d)
    (hr : G.IsRegularOfDegree d) {t : ℝ} (ht : 0 ≤ t) (htd' : t * (d:ℝ) ≤ 1/6) :
    t*lowToggleMass G/16 + Switch.triangles G/2 ≤
      gibbsMean G t (fun M => freeDegreeSquare G M + orderedFreeTriangles G M) := by
  have hE := total_edge_toggle_energy G hd hr ht htd'
  have htri := Switch.triangle_transfer G (x := t) (p := (1/2:ℝ)) (fun A hA => by
    have H := freeProbability_ge G ht (fun u => (hr.degree_eq u).le) A
    have hbound : (6/7:ℝ) ≤ (1+t*(d:ℝ))⁻¹ := by
      rw [← one_div,le_div_iff₀ (by positivity)]
      linarith
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (6/7:ℝ)) hbound A.card
    have hb : (6/7:ℝ)^3 ≤ (6/7:ℝ)^A.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hA
    exact (by norm_num : (1/2:ℝ) ≤ (6/7:ℝ)^3).trans (hb.trans (hp.trans H)))
  rw [gibbsMean_add]
  linarith

theorem lowActivity_toggle_discrepancy {q D : ℕ}
    (hn : Fintype.card V = 2*q*(D+1)) (hr : G.IsRegularOfDegree (D+1))
    {x : ℝ} (hx : 1/(6*((D:ℝ)+1)) ≤ x) :
    (lowToggleMass G + ((D:ℝ)+1)*Switch.triangles G)/(2400000*((D:ℝ)+1)^4) ≤
      logDiscrepancy G q (D+1) x := by
  apply low_activity_interval_gap G hn hr (lowToggleMass_nonneg G) (Switch.triangles_nonneg G) _ hx
  intro t ht₀ ht₁
  have ht : 0 ≤ t := (by positivity : 0 ≤ (1:ℝ)/(12*((D:ℝ)+1))).trans ht₀
  have htd : t*((D:ℝ)+1) ≤ 1/6 := by
    have H := mul_le_mul_of_nonneg_right ht₁ (show 0 ≤ (D:ℝ)+1 by positivity)
    have he : (1/(6*((D:ℝ)+1)))*((D:ℝ)+1) = 1/6 := by field_simp
    linarith
  exact lowActivity_actual_energy G (by omega : 0 < D+1) hr ht (by exact_mod_cast htd)

#print axioms lowActivity_toggle_discrepancy
end KiwiLean.R552
