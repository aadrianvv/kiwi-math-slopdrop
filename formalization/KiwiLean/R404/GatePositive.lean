import KiwiLean.R404.GateMoment
import KiwiLean.R404.GatePairCost
import KiwiLean.R404.ExteriorSharp
import KiwiLean.R404.FourShells

/-! A uniformly positive chance of an open pivotal with long gates
somewhere in a prescribed mesh box. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal ArmMenger
open scoped Classical

private theorem union_lower {A : Finset Site} {E : Site → Set Config}
    (meas : ∀ i, MeasurableSet (E i)) {a b t : ℝ} (ap : 0 < a) (bp : 0 < b) (tp : 0 < t)
    (first : a*t ≤ ∑ i ∈ A, (siteLaw critical).real (E i))
    (second : (∑ i ∈ A, ∑ j ∈ A, (siteLaw critical).real (E i ∩ E j)) ≤ b*t^2) :
    a^2/b ≤ (siteLaw critical).real (⋃ i ∈ A, E i) := by
  let M := b*t/a
  have mp : 0 < M := by unfold M; positivity
  have h := (mul_le_mul_of_nonneg_left first (by positivity : 0 ≤ 2*M)).trans
    ((union_moment (μ:=siteLaw critical) A E meas M).trans (add_le_add second le_rfl))
  have eq : 2*M*(a*t) = 2*(b*t^2) := by unfold M; field_simp
  have e : M^2 * (a^2/b) = b*t^2 := by unfold M; field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos mp)
  rw [e]
  linarith only [h,eq]

theorem critical_pivotal_lower {d : ℝ} (dp : 0 < d)
    (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℕ in atTop,
      c ≤ (siteLaw critical).real {ω | ∃ x ∈ boxAround 0 h,
        ω x = true ∧ shiftConfig x ω ∈ cross h (34*h) (34*h)} := by
  obtain ⟨a,ap,law⟩ := critical_long_lower (critical_lower_sharp dp sharp)
  obtain ⟨K,K1,power⟩ := Shore.balanced_four dp sharp
  let B := max 1 ((2*gatePairCost K * radialBudget (3/2)) * (2:ℝ)^(-(1/2:ℝ)))
  have bp : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨(a/2)^2/(9*B),by positivity,?_⟩
  filter_upwards [law,eventually_ge_atTop 1] with h low hp
  let A := (finite_boxAround (hub3 h) h).toFinset
  have sub : (A:Set Site) ⊆ boxAround (hub3 h) h := fun _ hx =>
    (Set.Finite.mem_toFinset _).mp hx
  have size : (A.card:ℝ) = (2*(h:ℝ)+1)^2 := by
    have e : A.card = (2*h+1)^2 := by
      rw [← Set.ncard_coe_finset,show (A:Set Site) = boxAround (hub3 h) h by
        ext; simp [A],ncard_boxAround]
    exact_mod_cast e
  have hr : 1 ≤ (h:ℝ) := by exact_mod_cast hp
  have pos : 0 < (h:ℝ) := Nat.cast_pos.mpr hp
  have first : a/2 * (h:ℝ)^(3/4:ℝ) ≤ ∑ i ∈ A, (siteLaw critical).real (occupiedGate h i) := by
    simp_rw [occupiedGate_mass]
    rw [Finset.sum_const,nsmul_eq_mul,size]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show (h:ℝ)^2 ≤ (2*(h:ℝ)+1)^2 by gcongr; linarith)
      (mul_nonneg (by norm_num) measureReal_nonneg))
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right low (by norm_num : (0:ℝ) ≤ 2))
      (Real.rpow_nonneg pos.le (3/4:ℝ))).trans_eq
    have e : (h:ℝ)^(5/4:ℝ)*(h:ℝ)^(3/4:ℝ) = (h:ℝ)^2 := by
      rw [← Real.rpow_add pos,show (5:ℝ)/4+3/4=2 by norm_num,Real.rpow_two]
    rw [← e]
    ring
  have second : (∑ i ∈ A, ∑ j ∈ A,
      (siteLaw critical).real (occupiedGate h i ∩ occupiedGate h j)) ≤
      9*B*((h:ℝ)^(3/4:ℝ))^2 := by
    apply (Finset.sum_le_sum (fun i hi => (occupied_row_cost K1 power hp A sub hi).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)))).trans
    rw [Finset.sum_const,nsmul_eq_mul,size]
    have cap : (2*(h:ℝ)+1)^2 ≤ 9*(h:ℝ)^2 := by nlinarith
    apply (mul_le_mul_of_nonneg_right cap (by positivity)).trans_eq
    have e : (h:ℝ)^2 * (h:ℝ)^(-(1/2:ℝ)) = ((h:ℝ)^(3/4:ℝ))^2 := by
      rw [← Real.rpow_two (h:ℝ),← Real.rpow_add pos,sq,← Real.rpow_add pos]
      norm_num
    rw [← e]
    ring
  let E := {ω : Config | ∃ x ∈ boxAround 0 h, ω ∈ occupiedGate h x}
  have me : MeasurableSet E := by
    rw [show E = ⋃ x ∈ boxAround 0 h, occupiedGate h x by ext; simp [E]]
    exact (finite_boxAround 0 h).measurableSet_biUnion (fun x _ => occupiedGate_measurable h x)
  change _ ≤ (siteLaw critical).real E
  rw [← (measurePreserving_shiftConfig critical (hub3 h)).measureReal_preimage me.nullMeasurableSet]
  apply (union_lower (occupiedGate_measurable h) (by positivity) (by positivity)
    (by positivity) first second).trans
  refine measureReal_mono ?_
  intro ω hω
  obtain ⟨x,hx,hit⟩ := mem_iUnion₂.mp hω
  have add : hub3 h + (x-hub3 h) = x := by abel
  refine ⟨x-hub3 h,?_,?_⟩
  · change latticeDist 0 (x-hub3 h) ≤ h
    rw [latticeDist,sub_zero]
    exact sub hx
  · have eq : shiftConfig (x-hub3 h) (shiftConfig (hub3 h) ω) = shiftConfig x ω := by
      funext y
      simp only [shiftConfig,← add_assoc,add]
    exact ⟨by change ω (hub3 h + (x-hub3 h)) = true; rw [add]; exact hit.1,
      by rw [eq]; exact hit.2⟩

#print axioms critical_pivotal_lower
end KiwiLean.R404.Triangular.Nolin.Gates
