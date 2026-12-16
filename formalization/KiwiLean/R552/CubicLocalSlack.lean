import KiwiLean.R552.LowActivityTest
import KiwiLean.R552.OccupancySlack

/-! # CUBIC (3): the quantitative low-activity slope estimate

Each oriented free wedge that closes into a triangle pays at least
x/2. Each oriented free edge contributes the square of its degree
difference, with factor x/2 before dividing by two for the orientations.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

private theorem telescoping_slope {D : ℕ} {a : ℝ} {h : ℕ → ℝ}
    (hs : ∀ i < D, a ≤ h i - h (i+1)) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ D) :
    ((t:ℝ)-(s:ℝ))*a ≤ h s-h t := by
  induction t with
  | zero =>
    have he : s = 0 := by omega
    subst s
    simp
  | succ t ih =>
    by_cases he : s = t+1
    · subst s; simp
    · have hst' : s ≤ t := by omega
      have hh := ih hst' (by omega)
      have hs' := hs t (by omega)
      push_cast
      linarith

private theorem square_slope {D u v : ℕ} {a : ℝ} {h : ℕ → ℝ}
    (hs : ∀ i < D, a ≤ h i - h (i+1))
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : u ≤ D+1) (hv' : v ≤ D+1) :
    a*((v:ℝ)-(u:ℝ))^2 ≤ ((v:ℝ)-(u:ℝ))*(h (u-1)-h (v-1)) := by
  have H (r s : ℕ) (hrs : r ≤ s) (hr : 1 ≤ r) (hs' : s ≤ D+1) :
      a*((s:ℝ)-(r:ℝ))^2 ≤ ((s:ℝ)-(r:ℝ))*(h (r-1)-h (s-1)) := by
    have hh := telescoping_slope hs (Nat.sub_le_sub_right hrs 1)
      (by omega : s-1 ≤ D)
    rw [Nat.cast_sub (hr.trans hrs),Nat.cast_sub hr,Nat.cast_one,sub_sub_sub_cancel_right] at hh
    have hrs' : (r:ℝ) ≤ s := by exact_mod_cast hrs
    have he := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hrs')
    convert he using 1
    ring
  rcases le_total u v with he | he
  · exact H u v he hu hv'
  · convert H v u he hv hu' using 1 <;> ring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def orderedFreeTriangles (M : Finset (Sym2 V)) : ℝ :=
  ∑ u ∈ free M, ∑ v ∈ freeNeighbors G M u, ∑ w ∈ (freeNeighbors G M v).erase u,
    if G.Adj u w then (1:ℝ) else 0

def freeDegreeSquare (M : Finset (Sym2 V)) : ℝ :=
  (1/2:ℝ) * freeEdgeSum G M (fun u v =>
    ((freeDegree G M v : ℝ) - (freeDegree G M u : ℝ))^2)

theorem graphSlack_ge_square_triangles {D : ℕ} (hr : G.IsRegularOfDegree (D+1))
    (M : Finset (Sym2 V)) {a : ℝ} {h : ℕ → ℝ} (hs : ∀ i < D, a ≤ h i-h (i+1)) :
    a*(freeDegreeSquare G M + orderedFreeTriangles G M) ≤ graphSlack G M h := by
  unfold graphSlack
  rw [mul_add,add_comm]
  apply add_le_add
  · unfold orderedFreeTriangles wedgeCorrection
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
      Finset.sum_le_sum fun w hw => ?_
    by_cases huw : G.Adj u w
    · simp only [huw,ite_true,mul_one]
      have hw' : w ∈ freeNeighbors G M u := (mem_freeNeighbors G).mpr
        ⟨((mem_freeNeighbors G).mp (Finset.mem_of_mem_erase hw)).1,huw⟩
      have hn := ((mem_freeNeighbors G).mp (Finset.mem_of_mem_erase hw)).2.ne
      have hu : 2 ≤ freeDegree G M u := by
        have hsub : ({v,w} : Finset V) ⊆ freeNeighbors G M u := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hv
          · rw [Finset.mem_singleton.mp hz]
            exact hw'
        simpa [freeDegree,hn] using Finset.card_le_card hsub
      have hb := (freeDegree_le G M u).trans_eq (hr.degree_eq u)
      have he := hs (freeDegree G M u-2) (by omega)
      rwa [show freeDegree G M u-2+1 = freeDegree G M u-1 by omega] at he
    · simp [huw]
  · unfold degreeCorrection freeDegreeSquare freeEdgeSum
    rw [← mul_assoc, mul_comm a, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
    have hvu : u ∈ freeNeighbors G M v :=
      (mem_freeNeighbors G).mpr ⟨hu,((mem_freeNeighbors G).mp hv).2.symm⟩
    exact square_slope hs (Finset.card_pos.mpr ⟨v,hv⟩) (Finset.card_pos.mpr ⟨u,hvu⟩)
      ((freeDegree_le G M u).trans_eq (hr.degree_eq u)) ((freeDegree_le G M v).trans_eq (hr.degree_eq v))

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem gibbsMean_mono {x : ℝ} (hx : 0 ≤ x) {f g : Finset (Sym2 V) → ℝ}
    (h : ∀ M : Matching G, f M.1 ≤ g M.1) :
    gibbsMean G x f ≤ gibbsMean G x g := by
  unfold gibbsMean
  apply div_le_div_of_nonneg_right _ (matchValue_pos G hx).le
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx _)
  exact Finset.sum_le_sum fun M _ => h ⟨M.1,M.2.1⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem gibbsMean_const_mul (x a : ℝ) (f : Finset (Sym2 V) → ℝ) :
    gibbsMean G x (fun M => a * f M) = a * gibbsMean G x f := by
  rw [gibbsMean,gibbsMean,← mul_div_assoc,Finset.mul_sum]
  apply congrArg (· / matchValue G x)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The derivative lower bound at low activity in the cubic argument,
with exact normalized sums and no slope or occupancy assumptions. -/
theorem low_activity_discrepancy_derivative {q D : ℕ}
    (hn : Fintype.card V = 2*q*(D+1)) (hr : G.IsRegularOfDegree (D+1))
    {x : ℝ} (hx : 0 < x) (hxd : x*((D:ℝ)+1) ≤ 1/6) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ ((D:ℝ)+1) ∧
      x^3 / (4*(1+x*c)) * gibbsMean G x (fun M => freeDegreeSquare G M + orderedFreeTriangles G M) ≤
        x * deriv (logDiscrepancy G q (D+1)) x := by
  obtain ⟨h,_,hb,hs,he⟩ := exists_lowActivityTest D hx hxd
  let c : ℝ := ((D:ℝ)+1)*h 0
  have h₀ := hb 0 (Nat.zero_le _)
  have hc : 0 ≤ c := mul_nonneg (by positivity) (by linarith [h₀.1])
  have hc' : c ≤ ((D:ℝ)+1) := by
    dsimp [c]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h₀.2 (by positivity : 0 ≤ (D:ℝ)+1)
  have hEq := discrepancy_derivative_of_test G hn hr hx h hc (fun r hr => by
    simpa only [Nat.cast_add,Nat.cast_one,c] using he r hr)
  have hM := gibbsMean_mono G hx.le (f := fun M =>
      (x/2)*(freeDegreeSquare G M + orderedFreeTriangles G M)) (g := fun M => graphSlack G M h)
    (fun M => graphSlack_ge_square_triangles G hr M.1 hs)
  rw [gibbsMean_const_mul] at hM
  refine ⟨c,hc,hc',?_⟩
  have H : 1 + x*c ≠ 0 := by positivity
  have H' : x^3 / (4*(1+x*c)) = x^2 / (2*(1+x*c)) * (x/2) := by
    field_simp [H]
    norm_num
  rw [hEq,H']
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hM (by positivity)

#print axioms low_activity_discrepancy_derivative

end KiwiLean.R552
