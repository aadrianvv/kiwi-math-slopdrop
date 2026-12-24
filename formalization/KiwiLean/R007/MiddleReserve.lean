import KiwiLean.R007.MiddleSeries

/-! # Exact area control needs only the net charge of the observed prefix -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w N : ℕ} {M R : ℝ}

theorem net_difference (hM : 0 < M) (u v : ArrayPair m) :
    (charge u:ℝ) - charge v = M * (net M u - net M v) := by
  have he (x : Fin m → ℕ) : cappedMass m x = arrayMass x := by
    apply sum_congr rfl
    intro i _
    rw [min_eq_right i.isLt]
  rw [net,net,add_sub_add_comm,effect_cap hM,effect_cap hM,he,he,he,he,charge,charge]
  push_cast
  field_simp
  ring

theorem net_range (hM : 0 < M) (_hm : 0 < m) {u v : ArrayPair m}
    (hu : |net M u| ≤ 2*R*√(m:ℝ)) (hv : |net M v| ≤ 2*R*√(m:ℝ)) :
    |(charge u:ℝ)-charge v| ≤ M*√(m:ℝ)*(4*R) := by
  rw [net_difference hM,abs_mul,abs_of_pos hM]
  apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hu hv)) hM.le).trans_eq
  ring

theorem net_price :
    ∀ᶠ N : ℕ in atTop, ∀ {M : ℝ} (hM : 0 < M) {m w : ℕ}, 0 < m → 2*N ≤ w →
      ((m+2*N:ℕ):ℝ) ≤ M → ∀ {R : ℝ}, 0 < R → ∀ (n : ℕ) (u : ArrayPair m),
      |net M u| ≤ 2*R*√(m:ℝ) →
      let q := boltzTilt M hM
      (pairLaw q (m+w)).real (sizeFiber n (m+w)) ≤
        completion q m w n u + smoothC * (M*√(m:ℝ)*(4*R)) / (N:ℝ)^3 +
        ticketCap N * (pairLaw q m).real (typical hM m R)ᶜ := by
  filter_upwards [completion_smooth,eventually_gt_atTop (0:ℕ)] with N h hN
  intro M hM m w hp hw hm R hr n u hu q
  let μ := pairLaw q m
  let A := (typical hM m R)ᶜ
  let B := completion q m w n u + smoothC * (M*√(m:ℝ)*(4*R)) / (N:ℝ)^3
  have hb : 0 ≤ B := by
    have := smooth_pos
    exact add_nonneg measureReal_nonneg (by positivity)
  have he (v : ArrayPair m) :
      completion q m w n v ≤ B + A.indicator (fun _ => ticketCap N) v := by
    by_cases hv : v ∈ typical hM m R
    · rw [Set.indicator_of_notMem (show v ∉ A from fun hh => hh hv),add_zero]
      apply sub_le_iff_le_add'.mp
      rw [le_div_iff₀' (by positivity)]
      exact (h hM hw hm n v u).trans (mul_le_mul_of_nonneg_left (net_range hM hp (net_typical hM hp hv) hu)
        smooth_pos.le)
    rw [Set.indicator_of_mem (show v ∈ A from hv)]
    exact le_add_of_nonneg_of_le hb (completion_bound hM hN hw hm n v)
  rw [fiber_int]
  have hi : Integrable (A.indicator (fun _ => ticketCap N)) μ :=
    (integrable_const _).indicator (Set.to_countable _).measurableSet
  have hi' : Integrable (fun v => B + A.indicator (fun _ => ticketCap N) v) μ :=
    (integrable_const _).add hi
  apply (integral_mono (completion_int q _ _ _) hi' he).trans_eq
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_indicator_const _ (Set.to_countable _).measurableSet,smul_eq_mul,mul_comm _ (ticketCap N)]

theorem first_cost (hM : 0 < M) (hN : 0 < N) (hw : 2*N ≤ w)
    (hm : ((m+2*N:ℕ):ℝ) ≤ M) (n : ℕ) (u : ArrayPair m)
    (B : Set (Fin w → ℕ)) :
    (tailPairLaw (boltzTilt M hM) m w).real
      {v | v ∈ finishes n u w ∧ v.1 ∈ B} ≤
      ticketCap N * (tailWingLaw (boltzTilt M hM) m w).real B := by
  let q := boltzTilt M hM
  let μ := tailWingLaw q m w
  let E (x : Fin w → ℕ) := {y | (x,y) ∈ finishes n u w ∧ x ∈ B}
  have bound (x : Fin w → ℕ) : μ.real (E x) ≤ B.indicator (fun _ => ticketCap N) x := by
    by_cases h : x ∈ B
    · rw [Set.indicator_of_mem h]
      have h' := ticket_bound hM hN hw hm n u x
      rw [ticket_eq] at h'
      exact le_trans (measureReal_mono (fun _ hy => hy.1)) h'
    rw [Set.indicator_of_notMem h]
    have he : E x = ∅ := Set.eq_empty_of_forall_notMem fun _ hy => h hy.2
    rw [he,measureReal_empty]
  rw [tailPairLaw,real_sections]
  have hi := (integrable_const (μ:=μ) (ticketCap N)).indicator (Set.to_countable B).measurableSet
  apply (integral_mono (sections_integrable μ μ E) hi bound).trans_eq
  rw [integral_indicator_const _ (Set.to_countable B).measurableSet,smul_eq_mul,mul_comm]


theorem tail_cost (hM : 0 < M) (hN : 0 < N) (hw : 2*N ≤ w)
    (hm : ((m+2*N:ℕ):ℝ) ≤ M) (n : ℕ) (u : ArrayPair m)
    (T : Set (Fin w → ℕ)) :
    let q := boltzTilt M hM
    completion q m w n u ≤ (tailPairLaw q m w).real
      {v | v ∈ finishes n u w ∧ v.1 ∈ T ∧ v.2 ∈ T} +
        2*(ticketCap N * (tailWingLaw q m w).real Tᶜ) := by
  intro q
  let B := {v : ArrayPair w | v ∈ finishes n u w ∧ v.1 ∉ T}
  let G := {v | v ∈ finishes n u w ∧ v.1 ∈ T ∧ v.2 ∈ T}
  let μ := tailPairLaw q m w
  have he : μ.real (Prod.swap ⁻¹' B) = μ.real B := by
    have H : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
    exact congrArg ENNReal.toReal (H.measure_preimage (Set.to_countable B).measurableSet.nullMeasurableSet)
  have hs : finishes n u w ⊆ G ∪ (B ∪ Prod.swap ⁻¹' B) := by
    intro v hv
    by_cases h : v.1 ∈ T ∧ v.2 ∈ T
    · exact Or.inl ⟨hv,h⟩
    right
    by_cases h1 : v.1 ∉ T
    · exact Or.inl ⟨hv,h1⟩
    right
    refine ⟨?_,show v.2 ∉ T from fun ht => h ⟨not_not.mp h1,ht⟩⟩
    simp only [finishes,Set.mem_ofPred,append_size,Prod.fst_swap,Prod.snd_swap] at hv ⊢
    omega
  have h := first_cost hM hN hw hm n u Tᶜ
  apply (measureReal_mono (μ:=μ) hs).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  apply (measureReal_union_le _ _).trans
  rw [he,two_mul]
  exact add_le_add h h

#print axioms tail_cost
#print axioms net_price
end KiwiLean.R007.Switch.Low.Middle
