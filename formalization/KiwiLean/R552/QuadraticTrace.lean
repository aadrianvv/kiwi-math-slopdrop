import KiwiLean.R552.QuadraticExceptions
import KiwiLean.R552.QuadraticGraphEnergy
import KiwiLean.R552.CodegreeTrace

/-! Turning the low-activity toggle gap into the codegree input used for
the uniform near-block rigidity theorem. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem neighbor_filter (a : V) : G.neighborFinset a = univ.filter (G.Adj a) := by
  ext b
  simp

omit [DecidableEq V] in
private theorem swap_neighbor_sums (f : V → V → ℝ) :
    (∑ a, ∑ b ∈ G.neighborFinset a, f a b) = ∑ a, ∑ b ∈ G.neighborFinset a, f b a := by
  simp only [neighbor_filter G,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    by_cases h : G.Adj a b
    · simp [h,h.symm]
    · have h' : ¬G.Adj b a := fun e => h e.symm
      simp [h,h']

theorem discrepancy_walk_sum (u v : V) :
    Switch.discrepancy G u v =
      ∑ z, ∑ a ∈ G.neighborFinset z, ∑ b ∈ G.neighborFinset z,
        (Switch.sigma G u v a-Switch.sigma G u v b)^2 := by
  classical
  let f (a b : V) := (Switch.sigma G u v a-Switch.sigma G u v b)^2
  unfold Switch.discrepancy
  change (∑ a, ∑ b, Switch.common G a b * f a b) = _
  simp only [Switch.common_ite,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  -- (b,a,z) → (z,a,b)
  conv_lhs =>
    enter [2,b]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by
    simp only [neighbor_filter G,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : G.Adj z a
    · simp [ha,ha.symm,G.adj_comm z]
      exact sum_congr rfl fun b _ => by
        by_cases hb : G.Adj b z
        · simp only [hb,ite_true,f]; ring
        · simp [hb]
    · have hh : ¬G.Adj a z := fun e => ha e.symm
      simp [ha,hh]

theorem discrepancy_le_full_toggle {d : ℕ} (hr : G.IsRegularOfDegree d) (u v : V) :
    Switch.discrepancy G u v ≤ (8*(d:ℝ)) *
      ∑ e ∈ G.edgeFinset, (toggleEdgeWeight (Switch.sigma G u v) e)^2 := by
  let σ := Switch.sigma G u v
  let K (z a : V) := (σ a+σ z)^2
  rw [discrepancy_walk_sum G]
  have hsum : (∑ z, ∑ a ∈ G.neighborFinset z, ∑ b ∈ G.neighborFinset z,
        (σ a-σ b)^2) ≤ ∑ z, ∑ a ∈ G.neighborFinset z, ∑ b ∈ G.neighborFinset z,
        (2*K z a+2*K z b) := by
    apply sum_le_sum
    intro z _
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    dsimp [K]
    nlinarith [sq_nonneg (σ a+σ b+2*σ z)]
  have he (z : V) :
      ∑ a ∈ G.neighborFinset z, ∑ b ∈ G.neighborFinset z, (2*K z a+2*K z b) =
      (4*(d:ℝ)) * ∑ a ∈ G.neighborFinset z, K z a := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree,hr.degree_eq]
    simp only [← mul_assoc,← mul_sum]
    ring
  simp_rw [he,← mul_sum] at hsum
  refine hsum.trans_eq ?_
  have hD := sum_dart_ends G K
  rw [← hD]
  have he' : (∑ e : G.Dart, K e.fst e.snd) =
      ∑ e : G.Dart, (toggleEdgeWeight σ e.edge)^2 := by
    exact sum_congr rfl fun e _ => by rw [dart_toggleWeight G]; simp [K,add_comm]
  rw [he',sum_dart_edge_twice G (fun e => (toggleEdgeWeight σ e)^2)]
  ring

theorem codegree_deficit_le_toggle {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d) :
    Switch.deficit G d + (d:ℝ) * Switch.triangles G ≤
      18 * (lowToggleMass G + (d:ℝ) * Switch.triangles G) := by
  have H := Switch.codegree_trace G hr
  have w (u v : V) (hv : v ∈ G.neighborFinset u) :
      Switch.discrepancy G u v ≤ (8*(d:ℝ)) *
        (matchingToggleWeight G {u,v} (Switch.sigma G u v) + 2*Switch.common G u v) :=
    (discrepancy_le_full_toggle G hr u v).trans (mul_le_mul_of_nonneg_left
      (full_toggle_sum_le G ((G.mem_neighborFinset u v).mp hv)) (by positivity))
  have J := sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v hv => w u v hv
  change Switch.totalDiscrepancy G ≤ _ at J
  simp_rw [← mul_sum,sum_add_distrib,←mul_sum] at J
  have he : (∑ u, ∑ v ∈ G.neighborFinset u, matchingToggleWeight G {u,v} (Switch.sigma G u v)) =
      2*lowToggleMass G := by unfold lowToggleMass; ring
  rw [he,← Switch.triangles] at J
  have K : (d:ℝ)*Switch.deficit G d ≤
      (8*(d:ℝ))*(2*lowToggleMass G+2*Switch.triangles G)+(d:ℝ)^2*Switch.triangles G :=
    H.trans (add_le_add_left J _)
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have K' : Switch.deficit G d ≤ 16*lowToggleMass G+(16+(d:ℝ))*Switch.triangles G := by
    apply (mul_le_mul_iff_right₀ hdp).mp
    nlinarith only [K]
  have h₁ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ d by exact_mod_cast hd) (Switch.triangles_nonneg G)
  nlinarith [lowToggleMass_nonneg G,h₁]

theorem codegree_discrepancy_bridge {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d)
    {x : ℝ} (hx : 1/(6*(d:ℝ)) ≤ x) :
    Switch.deficit G d / (d:ℝ)^4 + Switch.triangles G / (d:ℝ)^3 ≤
      43200000 * logDiscrepancy G q d x := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have H := codegree_deficit_le_toggle G hd hr
  have H' : (Switch.deficit G d + (d:ℝ)*Switch.triangles G)/(d:ℝ)^4 ≤
      18 * ((lowToggleMass G + (d:ℝ)*Switch.triangles G)/(d:ℝ)^4) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right H (by positivity)
  have L : (lowToggleMass G + (d:ℝ)*Switch.triangles G)/(2400000*(d:ℝ)^4) ≤
      logDiscrepancy G q d x := by
    obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simpa [Nat.cast_succ,Nat.succ_eq_add_one] using
      lowActivity_toggle_discrepancy G hn hr (by exact_mod_cast hx)
  have he : Switch.deficit G d / (d:ℝ)^4 + Switch.triangles G / (d:ℝ)^3 =
      (Switch.deficit G d + (d:ℝ)*Switch.triangles G)/(d:ℝ)^4 := by field_simp
  have hf : 18 * ((lowToggleMass G + (d:ℝ)*Switch.triangles G)/(d:ℝ)^4) =
      43200000 * ((lowToggleMass G + (d:ℝ)*Switch.triangles G)/(2400000*(d:ℝ)^4)) := by
    field_simp
    ring
  rw [he]
  rw [hf] at H'
  exact H'.trans (mul_le_mul_of_nonneg_left L (by norm_num : (0:ℝ) ≤ 43200000))

#print axioms codegree_discrepancy_bridge
end KiwiLean.R552
