import KiwiLean.R398.RadialSeries

/-!
# Absolute convergence up to the singular endpoint

For large n, the loss from n‖aₙ‖ to (n+1)‖aₙ₊₁‖ is at least
‖aₙ‖/12. Telescoping gives convergence, and the block [n,2n) then
controls the boundary term needed in the contiguous identity.
-/

namespace KiwiLean.R398.Arm.Transform.Radial

open KiwiLean.R404.Triangular Complex Set Filter Finset
open scoped Real Topology
noncomputable section

theorem coeff_decrease (s : ℂ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1) * ‖coeff s j (n+1)‖ + ‖coeff s j n‖/12 ≤
      n * ‖coeff s j n‖ := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (12 * ‖(4/3:ℂ)*s‖ + 2))] with n big
  change 12 * ‖(4/3:ℂ)*s‖ + 2 ≤ (n:ℝ) at big
  have large : 1 ≤ (n:ℝ) := by linarith [norm_nonneg ((4/3:ℂ)*s)]
  have l : 5/6 ≤ lower j := by unfold lower;linarith [Nat.cast_nonneg (α := ℝ) j]
  have bound : ‖quad s n‖ ≤ ((n:ℝ) - 1/12) * (lower j + n) := by
    refine (quad_bound s n).trans ?_
    nlinarith
  have p := lower_pos j
  apply le_of_mul_le_mul_left _ (by positivity : 0 < lower j + (n:ℝ))
  linarith only [coeff_norm s j n,mul_le_mul_of_nonneg_right bound (norm_nonneg (coeff s j n))]

theorem coeff_summable (s : ℂ) (j : ℕ) : Summable (fun n => ‖coeff s j n‖) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (coeff_decrease s j)
  apply (summable_nat_add_iff N).mp
  apply summable_of_sum_range_le (c := 12*N*‖coeff s j N‖) (fun _ => norm_nonneg _)
  let a := fun n : ℕ => 12*((n:ℝ)+N)*‖coeff s j (n+N)‖
  intro m
  have step (n : ℕ) : ‖coeff s j (n+N)‖ ≤ a n - a (n+1) := by
    have e := hN (n+N) (Nat.le_add_left N n)
    rw [add_right_comm n N 1,Nat.cast_add] at e
    unfold a
    push_cast
    linarith only [e]
  refine (sum_le_sum (s := range m) (fun n _ => step n)).trans ?_
  rw [sum_range_sub']
  refine (sub_le_self _ (by unfold a;positivity)).trans ?_
  simp [a]

theorem coeff_tail_anti (s : ℂ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Antitone (fun i : ℕ => ‖coeff s j (n+i)‖) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (coeff_decrease s j)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply antitone_nat_of_succ_le
  intro i
  change ‖coeff s j (n+(i+1))‖ ≤ ‖coeff s j (n+i)‖
  rw [← add_assoc]
  have e := hN (n+i) (hn.trans (Nat.le_add_right n i))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n+i:ℕ):ℝ)+1)
  linarith only [e,norm_nonneg (coeff s j (n+i))]

theorem double_tends : Tendsto (fun n : ℕ => n+n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id

theorem coeff_last (s : ℂ) (j : ℕ) :
    Tendsto (fun n : ℕ => ((n+n:ℕ):ℂ) * coeff s j (n+n)) atTop (𝓝 0) := by
  have a := (coeff_summable s j).hasSum.tendsto_sum_nat
  have limit := ((a.comp double_tends).sub a).const_mul (2:ℝ)
  rw [sub_self,mul_zero] at limit
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ limit
  filter_upwards [coeff_tail_anti s j] with n anti
  have bound : ∑ _i ∈ range n, ‖coeff s j (n+n)‖ ≤
      ∑ i ∈ range n, ‖coeff s j (n+i)‖ :=
    sum_le_sum fun _ hi => anti (mem_range.mp hi).le
  rw [sum_const,card_range,nsmul_eq_mul] at bound
  simp only [Function.comp_apply,sum_range_add,norm_mul,Complex.norm_natCast]
  rw [Nat.cast_add]
  linarith only [bound]

end
end KiwiLean.R398.Arm.Transform.Radial
