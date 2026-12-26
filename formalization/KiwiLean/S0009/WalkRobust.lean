import KiwiLean.S0009.Walk

/-! The robust separation event is unaffected by any fixed initial
segment of the increments, and is measurable on the path space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

lemma robust_change {w v : Path} {m : ℕ} (e : shift w m = shift v m)
    {b : ℕ → ℝ} (h : w ∈ Robust b) : v ∈ Robust b := by
  intro k
  let d := position v m - position w m
  let l := k + 2*m + d.natAbs
  refine ((h l).and_eventually (eventually_ge_atTop m)).mono ?_
  rintro n ⟨⟨z,hz⟩,mn⟩
  refine ⟨z-position w m+position v m,fun y hy => ?_⟩
  have P : ((y-position v m+position w m : ℤ):ℝ) ≤ b n + l := by
    have Q : -d ≤ (d.natAbs:ℤ) := by omega
    have H : -(d:ℝ) ≤ (d.natAbs:ℝ) := by
      have J := (Int.cast_le (R := ℝ)).mpr Q
      simpa only [Int.cast_neg,Int.cast_natCast] using J
    unfold d at H
    unfold l
    push_cast at H ⊢
    linarith [(show 0 ≤ (m:ℝ) by positivity)]
  have A := hz _ P
  have B := finite_change e.symm mn y
  have C := finite_change e mn z
  unfold l at A
  omega

lemma robust_invariant (b : ℕ → ℝ) (m : ℕ) (w v : Path) (e : ∀ i, m ≤ i → w i = v i) :
    w ∈ Robust b ↔ v ∈ Robust b := by
  have H : shift w m = shift v m := funext fun _ => e _ (Nat.le_add_right _ _)
  exact ⟨robust_change H,robust_change H.symm⟩

lemma position_meas (n : ℕ) : Measurable (fun w : Path => position w n) := by
  unfold position
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply _)

lemma visits_meas (n : ℕ) (z : ℤ) : Measurable (fun w : Path => visits w n z) := by
  unfold visits
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurableSet_eq_fun (position_meas i) measurable_const)
    measurable_const measurable_const

lemma ahead_meas (n : ℕ) (x : ℝ) (k : ℕ) : MeasurableSet {w | Ahead w n x k} := by
  simp only [Ahead,ofPred_exists,ofPred_forall]
  refine MeasurableSet.iUnion fun z => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt ((visits_meas n y).add_const k) (visits_meas n z)

lemma robust_meas (b : ℕ → ℝ) : MeasurableSet (Robust b) := by
  simp only [Robust,frequently_atTop,ofPred_forall,ofPred_exists,ofPred_and]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun m =>
    MeasurableSet.iUnion fun n => ?_
  exact (MeasurableSet.const _).inter (ahead_meas n _ k)

end KiwiLean.S0009
