import KiwiLean.R404.Dec23ThreeFromAnchoredQueries
/-! True three-arm price at smaller ranks. Only the single analytic Fisher cone is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

theorem small_rank_three_aperture {K M D:ℝ}(K1:1≤K) (env:CriticalEnvelope M D):
    ∃b:ℝ,0<b ∧ ∀(Q:ShellQuery) (p:Icc (0:ℝ) 1),(critical:ℝ)≤p→
       ((p:ℝ)-critical)*Q.scale≤b→WeightedLowerQueries Q p K anchorWeight→
       ∀x:Site,∀s t:ℕ,2≤s→s≤t→(t:ℝ)≤(Q.outer:ℝ)/2→
         (siteLaw p).real {w|ThreeAnnulus w x s t}≤tripleCoeff M D (annFourCost K)*((s:ℝ)/t)^(5/16:ℝ):=by
  let C:=pivotalSumConstant (completeCoeff M D (tripleCoeff M D (annFourCost K)))
  let P:=max 1 C
  have P1:1≤P:=le_max_left _ _
  have P0:=zero_lt_one.trans_le P1
  let b:=min (1/4:ℝ) P⁻¹
  have bp:0<b:=lt_min (by norm_num) (inv_pos.mpr P0)
  refine ⟨b,bp,?_⟩
  intro Q p cp dose lower
  have qpos:0<(Q.outer:ℝ):=Nat.cast_pos.mpr (Q.pos.trans_le Q.ordered)
  have qone:1≤(Q.outer:ℝ):=by exact_mod_cast (Q.pos.trans_le Q.ordered)
  have sc:1≤Q.scale:=Real.one_le_rpow qone (by norm_num)
  have posδ:=sub_nonneg.mpr cp
  have range:|(p:ℝ)-(critical:ℝ)|≤1/4:=by rw [abs_of_nonneg posδ];exact (le_mul_of_one_le_right posδ sc).trans (dose.trans (min_le_left _ _))
  have small:2*((Q.outer:ℝ)/4)<(Q.outer:ℝ):=by linarith
  have grow:((Q.outer:ℝ)/4)^(3/4:ℝ)≤Q.scale:=Real.rpow_le_rpow (by positivity) (by linarith only [qpos]) (by norm_num)
  have budget: |(p:ℝ)-(critical:ℝ)| *(C*((Q.outer:ℝ)/4)^(3/4:ℝ))≤1:=by
    rw [abs_of_nonneg posδ]
    calc _≤((p:ℝ)-critical)*(P*Q.scale):=mul_le_mul_of_nonneg_left
              (mul_le_mul (le_max_right _ _) grow (Real.rpow_nonneg (by positivity) _) P0.le) posδ
         _=(((p:ℝ)-critical)*Q.scale)*P:=by ring
         _≤P⁻¹*P:=mul_le_mul_of_nonneg_right (dose.trans (min_le_right _ _)) P0.le
         _=1:=inv_mul_cancel₀ P0.ne'
  intro x s t s2 st tQ
  exact actual_three_from_smaller K1 env lower cp small range budget x s t s2 st (by linarith only [tQ])


#print axioms small_rank_three_aperture
end KiwiLean.R404.Triangular.ArmMenger