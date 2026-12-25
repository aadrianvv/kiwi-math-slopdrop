import KiwiLean.R033.ReversePrefixPrice

/-! No smallness assumption on the suffix envelope. A fixed initial strip
absorbs the finitely many shells whose displacements exceed one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss

def reverseEnvelope (D s t : ℝ) : ℝ := D * exp (-(1/2:ℝ) * |t-s|)

theorem reverse_envelope_price (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {J D : ℝ} (jp : 0 ≤ J) (dp : 0 ≤ D) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a b : ℝ}, 0 < a → 2*a ≤ b →
    ∀ (Q : PathLaw (windowKernel a b)) {ι κ η : Type}
      [Countable ι] [Countable κ] [Countable η] (t k : ι → ℝ) (u : κ → ℝ) (v : η → ℝ),
    (∀ i, a ≤ exp (t i) ∧ exp (t i) ≤ b) → (∀ i, 0 ≤ k i) →
    (∀ i, u i ∈ Icc (log a-J) (log a)) → (∀ i, v i ≤ log a-J) →
    r * Q.μ.real {w | ∀ i, Q.X (t i) w ≤ k i + reverseEnvelope D (log a) (t i)} ≤
      Q.μ.real ({w | ∀ i, Q.X (t i) w ≤ k i - reverseEnvelope D (log a) (t i)} ∩
        ({w | ∀ i, Q.X (u i) w ≤ -D} ∩
          {w | ∀ i, Q.X (v i) w ≤ exteriorWall (log a) (v i)})) := by
  let f := fun j : ℕ => D * exp (-(1/2:ℝ)) ^ j
  have fp (j) : 0 ≤ f j := mul_nonneg dp (pow_nonneg (exp_pos _).le _)
  have sf : Summable f :=
    (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by norm_num))).mul_left _
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (sf.tendsto_atTop_zero.eventually_lt_const (show (0:ℝ) < 1 by norm_num))
  let e := fun j => min (f j) 1
  have he (j) : e j ∈ Icc (0:ℝ) 1 :=
    ⟨le_min (fp j) zero_le_one,min_le_right _ _⟩
  have se : Summable e := Summable.of_nonneg_of_le (fun j => (he j).1)
    (fun j => min_le_left _ _) sf
  obtain ⟨r,rp,price⟩ := reverse_prefix_price F G jp (Nat.cast_nonneg N) dp he se fp sf
  refine ⟨r,rp,?_⟩
  intro a b ha hw Q ι κ η _ _ _ t k u v band kp hu hv
  let aux := {i // distanceZone (t i) (log a) < N}
  let l : κ ⊕ aux → ℝ := Sum.elim u (fun i => t i.val)
  have hl (i) : l i ∈ Icc (log a-J) (log a+N) := by
    cases i with
    | inl i => exact ⟨(hu i).1,(hu i).2.trans (le_add_of_nonneg_right (Nat.cast_nonneg N))⟩
    | inr i =>
      have lo := (log_le_iff_le_exp ha).mpr (band i.val).1
      have hi := ((zone_interval (s := log a) (t := t i.val) rfl).2 lo).2
      have sub : (distanceZone (t i.val) (log a) : ℝ) + 1 ≤ N := by
        exact_mod_cast Nat.succ_le_of_lt i.property
      change t i.val ∈ Icc _ _
      exact ⟨(sub_le_self _ jp).trans lo,by linarith only [hi,sub]⟩
  have bound (i) : reverseEnvelope D (log a) (t i) ≤ f (distanceZone (t i) (log a)) :=
    mul_le_mul_of_nonneg_left (zone_wall_upper (by norm_num) _ _) dp
  apply le_trans _ ((price ha hw Q t k l v band kp hl hv).trans _)
  · apply mul_le_mul_of_nonneg_left _ rp.le
    apply measureReal_mono _ (measure_ne_top Q.μ _)
    intro w h i
    exact (h i).trans (add_le_add_right (bound i) _)
  · apply measureReal_mono _ (measure_ne_top Q.μ _)
    intro w h
    refine ⟨fun i => ?_,fun i => h.2.1 (.inl i),h.2.2⟩
    by_cases small : distanceZone (t i) (log a) < N
    · have hD : reverseEnvelope D (log a) (t i) ≤ D := by
        apply mul_le_of_le_one_right dp
        exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))
      exact (h.2.1 (.inr ⟨i,small⟩)).trans (by linarith only [hD,kp i])
    · have g := h.1 i
      rw [show e (distanceZone (t i) (log a)) = f (distanceZone (t i) (log a))
        from min_eq_left (hN _ (le_of_not_gt small)).le] at g
      exact g.trans (sub_le_sub_left (bound i) _)

#print axioms reverse_envelope_price
end KiwiLean.R033
