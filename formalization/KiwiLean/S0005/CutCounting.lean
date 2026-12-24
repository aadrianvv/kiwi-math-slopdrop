import KiwiLean.S0005.CutLattice

/-! S0005. The second moment estimate at all lattice resolutions.
The geometric series converges because the success probability times
the branching factor exceeds one. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

namespace Plan
variable (P : Plan)
variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

def spread (μ : Measure Ω) (W : ℝ → Ω → ℂ) :=
  (3 / P.q μ W ^ 5) * (1-(P.q μ W * P.B)⁻¹)⁻¹

omit [IsProbabilityMeasure μ] in
theorem spread_pos (g : 1 < P.q μ W * P.B) : 0 < P.spread μ W := by
  have H := P.q_pos g
  have K := sub_pos.mpr (inv_lt_one_of_one_lt₀ g)
  unfold spread
  positivity

private theorem series {z : ℝ} (g : 1 < z) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (z⁻¹)^k) ≤ (1-z⁻¹)⁻¹ := by
  rw [←one_div (1-z⁻¹),le_div_iff₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ g)),geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg (inv_nonneg.mpr (by linarith)) _)

omit [IsProbabilityMeasure μ] in
private theorem count_rate (g : 1 < P.q μ W * P.B) (i : Fin (P.B^n)) :
    (∑ k ∈ Finset.range (n+1),
      (P.near i k).card * ((P.q μ W ^ n)^2 / (P.q μ W ^ (k+5)))) ≤
      P.spread μ W * (P.B:ℝ)^n * (P.q μ W ^ n)^2 := by
  let q := P.q μ W
  let b := (P.B:ℝ)
  let c := 3/q^5 * b^n * (q^n)^2
  have p : 0 < q := P.q_pos g
  have r : 0 < b := P.Bpos
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), c * ((q*b)⁻¹)^k := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      apply le_trans (mul_le_mul_of_nonneg_right (P.near_card i K) (by positivity))
      change 3*b^(n-k) * ((q^n)^2/(q^(k+5))) ≤ _
      have e : b^n = b^(n-k)*b^k := by rw [←pow_add,Nat.sub_add_cancel K]
      apply le_of_eq
      unfold c
      rw [e,pow_add,inv_pow,mul_pow]
      field_simp
    _ ≤ c * (1-(q*b)⁻¹)⁻¹ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (series g n) (by unfold c; positivity)
    _ = _ := by unfold c q b spread; ring

private theorem one_center (h : Brownian μ W) (g : 1 < P.q μ W * P.B)
    (i : Fin (P.B^n)) :
    (∑ j : Fin (P.B^n), μ.real (P.pile W (P.center i) 0 n ∩ P.pile W (P.center j) 0 n)) ≤
      P.spread μ W * (P.B:ℝ)^n * (P.q μ W ^ n)^2 := by
  let f (k : ℕ) := (P.q μ W ^ n)^2 / (P.q μ W ^ (k+5))
  have p := P.q_pos g
  have f0 (k : ℕ) : 0 ≤ f k := by unfold f; positivity
  apply le_trans _ (P.count_rate g i)
  have e (k : ℕ) : ((P.near i k).card:ℝ) * f k =
      ∑ j : Fin (P.B^n), if j ∈ P.near i k then f k else 0 := by
    rw [←Finset.sum_filter]
    simp
  change _ ≤ ∑ k ∈ Finset.range (n+1), ((P.near i k).card:ℝ) * f k
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun j _ => ?_)
  obtain ⟨k,hk,hj,hl⟩ := P.index i j
  refine le_trans ?_ (Finset.single_le_sum (f:=fun a => if j ∈ P.near i a then f a else 0)
    (fun a _ => by split <;> simp [f0]) hk)
  rw [ite_eq_left hj]
  exact P.pair_bound h g (P.center_mem i) (P.center_mem j) hl (Finset.mem_filter.mp hj).2
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

theorem second (h : Brownian μ W) (g : 1 < P.q μ W * P.B) (n : ℕ) :
    (∑ i : Fin (P.B^n), ∑ j : Fin (P.B^n),
      μ.real (P.pile W (P.center i) 0 n ∩ P.pile W (P.center j) 0 n)) ≤
      P.spread μ W * ((P.B:ℝ)^n * (P.q μ W ^ n))^2 := by
  apply le_trans (Finset.sum_le_sum (fun i _ => P.one_center h g (n:=n) i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  exact le_of_eq (by ring)

end Plan
#print axioms Plan.second
end KiwiLean.S0005.Cut
