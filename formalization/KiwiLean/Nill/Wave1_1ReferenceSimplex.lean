import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

open scoped BigOperators
namespace KiwiLean.Wave1_1

theorem simplex_coordinates_mem
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] (b : OrthonormalBasis I ℝ E) (K : Set E)
    (hK : Convex ℝ K) (h0 : 0 ∈ K) (hb : ∀ i, b i ∈ K)
    (x : E) (hnon : ∀ i, 0 ≤ b.repr x i) (hsum : ∑ i, b.repr x i ≤ 1) :
    x ∈ K := by
  classical
  let w : Option I → ℝ := fun i => i.elim (1 - ∑ j, b.repr x j) (fun j => b.repr x j)
  let v : Option I → E := fun i => i.elim 0 b
  have hw (i : Option I) : 0 ≤ w i := by
    cases i with
    | none => exact sub_nonneg.mpr hsum
    | some j => exact hnon j
  have hv (i : Option I) : v i ∈ K := by cases i with
    | none => exact h0
    | some j => exact hb j
  have hws : ∑ i, w i = 1 := by rw [Fintype.sum_option]; dsimp [w]; ring
  have hx := hK.sum_mem (t := Finset.univ) (fun i _ => hw i) hws (fun i _ => hv i)
  rw [Fintype.sum_option] at hx
  simpa only [w, v, Option.elim_none, Option.elim_some, smul_zero, zero_add,
    b.sum_repr] using hx

/-- Fixed balls inside the translated reference simplex and outside the
translated barycentric coordinate box. -/
theorem reference_simplex_ball_bounds
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] (b : OrthonormalBasis I ℝ E) (K : Set E)
    (hK : Convex ℝ K) (h0 : 0 ∈ K) (hb : ∀ i, b i ∈ K)
    (hbox : ∀ x ∈ K, ∀ i, |b.repr x i| ≤ 1) :
    ∃ c : E,
      (∀ x, ‖x‖ ≤ (1 / ((Fintype.card I : ℝ) + 1)) ^ 2 → x + c ∈ K) ∧
      (∀ x ∈ K, ‖x - c‖ ≤ 2 * (Fintype.card I : ℝ)) := by
  classical
  let d : ℝ := Fintype.card I
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let q : ℝ := 1 / (d+1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by dsimp [q]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hdq : (d+1) * q = 1 := by dsimp [q]; field_simp
  let c := b.repr.symm (WithLp.toLp 2 (fun _ : I => q))
  have hc (i : I) : b.repr c i = q := by simp [c]
  refine ⟨c, ?_, ?_⟩
  · intro x hx
    change ‖x‖ ≤ q ^ 2 at hx
    have hcoord (i : I) : |b.repr x i| ≤ q ^ 2 := by
      have ha := PiLp.norm_apply_le (b.repr x) i
      rw [b.repr.norm_map, Real.norm_eq_abs] at ha
      exact ha.trans hx
    have hq2 : q ^ 2 ≤ q := by nlinarith
    apply simplex_coordinates_mem b K hK h0 hb
    · intro i
      rw [map_add, PiLp.add_apply, hc]
      linarith [(abs_le.mp (hcoord i)).1]
    · have hsum : ∑ i, b.repr (x+c) i ≤ d * (q + q^2) := by
        calc
          _ ≤ ∑ _ : I, (q+q^2) := Finset.sum_le_sum (fun i _ => by
            rw [map_add, PiLp.add_apply, hc]
            linarith [(abs_le.mp (hcoord i)).2])
          _ = d * (q+q^2) := by simp [d, nsmul_eq_mul]; ring
      have hcalc : d * (q + q^2) = 1 - q^2 := by
        calc
          d * (q+q^2) = (d+1)*q*(1+q) - q - q^2 := by ring
          _ = 1 - q^2 := by rw [hdq]; ring
      exact hsum.trans (by rw [hcalc]; nlinarith)
  · intro x hx
    calc
      ‖x - c‖ = ‖∑ i, b.repr (x-c) i • b i‖ := congrArg norm (b.sum_repr (x-c)).symm
      _ ≤ ∑ i, ‖b.repr (x-c) i • b i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : I, (2 : ℝ) := Finset.sum_le_sum (fun i _ => by
        rw [norm_smul, Real.norm_eq_abs, b.norm_eq_one, mul_one, map_sub, PiLp.sub_apply, hc]
        exact (abs_sub _ _).trans (by rw [abs_of_pos hq]; linarith [hbox x hx i]))
      _ = 2 * (Fintype.card I : ℝ) := by simp [nsmul_eq_mul, mul_comm]

#print axioms reference_simplex_ball_bounds
end KiwiLean.Wave1_1

