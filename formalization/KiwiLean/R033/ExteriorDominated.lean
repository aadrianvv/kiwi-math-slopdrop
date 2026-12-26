import KiwiLean.R033.ExteriorEnvelopeTail

/-! Average ratios that converge on every bounded weighted envelope.
The first successful integer envelope provides an integrable bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem exterior_envelope_ae (F : FBM.{0} (1/2)) (G : PathLaw stationary) :
    ∀ᵐ w ∂G.μ, ∃ k : ℕ, w ∈ exteriorEnvelope G k := by
  let A := fun k : ℕ => (exteriorEnvelope G k)ᶜ
  have S : Summable (fun k : ℕ => G.μ.real (A k)) := by
    simpa only [zero_mul,exp_zero,mul_one] using exteriorEnvelope_summable F G (le_refl 0)
  have fin : (∑' j, G.μ (A j)) ≠ ∞ := by
    have eq : (∑' j, ENNReal.ofReal (G.μ.real (A j))) = ∑' j, G.μ (A j) :=
      tsum_congr fun j => ofReal_measureReal (measure_ne_top G.μ (A j))
    rw [← eq]
    exact S.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem fin] with w h
  obtain ⟨k,hk⟩ := h.exists
  exact ⟨k,not_not.mp hk⟩

theorem exterior_dominated (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {C : ℝ} (cp : 0 ≤ C) (f : ℕ → G.Ω → ℝ) (mf : ∀ n, Measurable (f n))
    (bound : ∀ n (w : G.Ω) (k : ℕ), w ∈ exteriorEnvelope G k → ‖f n w‖ ≤ exp (C*k))
    (lim : ∀ (w : G.Ω) (k : ℕ), w ∈ exteriorEnvelope G k →
      ∃ c : ℝ, Tendsto (fun n => f n w) atTop (𝓝 c)) :
    ∃ c : ℝ, Tendsto (fun n => ∫ w, f n w ∂G.μ) atTop (𝓝 c) := by
  classical
  let h : ℕ → G.Ω → ℝ
    | 0 => fun _ => 1
    | k+1 => (exteriorEnvelope G k)ᶜ.indicator (fun _ => exp (C*((k:ℝ)+1)))
  have hp (k) (w) : 0 ≤ h k w := by
    cases k
    · exact zero_le_one
    exact Set.indicator_nonneg (fun _ _ => (exp_pos _).le) w
  have ih (k) : Integrable (h k) G.μ := by
    cases k with
    | zero => exact integrable_const _
    | succ k => exact (integrable_const _).indicator (exteriorEnvelope_meas ..).compl
  have s : Summable (fun k => ∫ w, h k w ∂G.μ) := by
    apply (summable_nat_add_iff 1).mp
    refine (exteriorEnvelope_summable F G cp).congr ?_
    intro k
    simp only [h,integral_indicator (exteriorEnvelope_meas G k).compl,setIntegral_const,smul_eq_mul]
  have sn : Summable (fun k => ∫ w, ‖h k w‖ ∂G.μ) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hp _ _)] using s
  let H := fun w => ∑' k, h k w
  have IH : Integrable H G.μ := by
    by_contra fail
    have big : (1:ℝ) ≤ ∫ w, H w ∂G.μ := by
      unfold H
      rw [← integral_tsum_of_summable_integral_norm ih sn]
      have one : (1:ℝ) = ∫ w, h 0 w ∂G.μ := by simp [h]
      exact one.trans_le (s.le_tsum 0 fun k _ => integral_nonneg (hp k))
    rw [integral_undef fail] at big
    exact one_pos.not_ge big
  let v := fun w => limUnder atTop (fun n => f n w)
  refine ⟨_,tendsto_integral_of_dominated_convergence (f:=v) H
    (fun n => (mf n).aestronglyMeasurable) IH ?_ ?_⟩
  · intro n
    filter_upwards [exterior_envelope_ae F G] with w hw
    let j := Nat.find hw
    have hit : w ∈ exteriorEnvelope G j := Nat.find_spec hw
    have finite : Summable (fun k => h k w) := by
      apply summable_of_ne_finset_zero (s := Finset.range (j+1))
      intro k hk
      have gt := Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
      cases k with
      | zero => omega
      | succ k =>
        have le : j ≤ k := by omega
        have inE : w ∈ exteriorEnvelope G k :=
          exteriorEnvelope_mono G (by exact_mod_cast le) hit
        exact indicator_of_notMem (notMem_compl_iff.mpr inE) _
    have large : exp (C*(j:ℝ)) ≤ h j w := by
      cases eq : j with
      | zero => simp [h]
      | succ k =>
        have out : w ∉ exteriorEnvelope G k := Nat.find_min hw (show k < j by omega)
        simp only [h,indicator_of_mem (mem_compl out),Nat.cast_add,Nat.cast_one,le_refl]
    exact (bound n w j hit).trans (large.trans (finite.le_tsum j fun k _ => hp k w))
  filter_upwards [exterior_envelope_ae F G] with w hw
  obtain ⟨k,hk⟩ := hw
  exact tendsto_nhds_limUnder (lim w k hk)

#print axioms exterior_dominated
end KiwiLean.R033
