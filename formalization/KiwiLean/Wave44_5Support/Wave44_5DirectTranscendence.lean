module

public import KiwiLean.Wave44_5Support.Wave44_5AffineSpecialization
public import KiwiLean.Wave44_5Support.Wave44_5Nishioka

@[expose] public section

namespace KiwiLean.Wave44_5
open scoped BigOperators Topology NNReal
open Filter Set Polynomial AffineOrbit

private noncomputable def integralSeries (q : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if n=0 then 0 else (unborderedCount q n:ℤ))

private theorem evalWordSeries (q : ℕ) (z : ℂ) (hz : (q:ℝ)*‖z‖ < 1) :
    EvalAt z (integralSeries q) (wordSeries q z) := by
  have he (n : ℕ) : evalTerm z (integralSeries q) n = coefficient q n*z^n := by
    by_cases h : n=0 <;> simp [evalTerm,integralSeries,coefficient,h]
  refine ⟨?_,?_⟩
  · simp_rw [he,norm_mul,norm_pow]
    have h := summable_geometric_of_lt_one (show 0 ≤ (q:ℝ)*‖z‖ by positivity) hz
    refine h.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (norm_coefficient_le q n) (by positivity)
  · change HasSum (fun n => evalTerm z (integralSeries q) n) _
    simp_rw [he]
    exact (wordSeries_summable q z hz).hasSum

private noncomputable def evaluateAux {m : ℕ} (c : Fin (m+1) × Fin (m+1) → ℤ)
    (z y : ℂ) : ℂ :=
  ∑ p, (c p:ℂ)*z^p.1.val*y^p.2.val

private theorem wordAux_not_eventually_zero (q : ℕ) (hq : 2 ≤ q) {m : ℕ}
    (c : Fin (m+1) × Fin (m+1) → ℤ) (hc : c ≠ 0) :
    ¬ (∀ᶠ z : ℂ in 𝓝 0, evaluateAux c z (wordSeries q z) = 0) := by
  classical
  intro hz
  let P (j : ℕ) : ℂ[X] := if hj : j<m+1 then
    ∑ i : Fin (m+1), Polynomial.monomial i.val (c (i,⟨j,hj⟩):ℂ) else 0
  have hP (i j : Fin (m+1)) : (P j.val).coeff i.val = (c (i,j):ℂ) := by
    simp only [P, j.isLt, dite_true, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro t _ ht
      have hh : t.val ≠ i.val := fun h => ht (Fin.ext h)
      simp [hh]
    · simp
  obtain ⟨ij,hij⟩ : ∃ ij, c ij ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  let s := (Finset.range (m+1)).filter fun j => P j ≠ 0
  have hmem : ij.2.val ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ij.2.isLt,?_⟩
    intro h
    have H := hP ij.1 ij.2
    rw [h,Polynomial.coeff_zero] at H
    exact hij (by exact_mod_cast H.symm)
  let d := s.max' ⟨_,hmem⟩
  have hd := Finset.mem_filter.mp (Finset.max'_mem s (by exact ⟨_,hmem⟩))
  apply wordSeries_no_polynomial_relation q hq d P hd.2
  filter_upwards [hz] with z hz
  have he : evaluateAux c z (wordSeries q z)
      = ∑ j ∈ Finset.range (m+1), (P j).eval z * wordSeries q z^j := by
    unfold evaluateAux
    rw [Fintype.sum_prod_type_right, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [P,j.isLt,dite_true,Polynomial.eval_finsetSum,Polynomial.eval_monomial,Finset.sum_mul]
  have hred :
      (∑ j ∈ Finset.range (d+1), (P j).eval z * wordSeries q z^j)
        = ∑ j ∈ Finset.range (m+1), (P j).eval z * wordSeries q z^j := by
    refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hd.1; omega)) ?_
    intro j hj hj'
    have hPj : P j = 0 := by
      by_contra h
      have hh : j ≤ d := Finset.le_max' s j (Finset.mem_filter.mpr ⟨hj,h⟩)
      exact hj' (Finset.mem_range.mpr (by omega))
    simp [hPj]
  rw [hred,← he,hz]

private theorem wordAux_orbit (q : ℕ) (hq : 2 ≤ q) {a : ℂ} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (m : ℕ) (hm : 0 < m) :
    ∃ (c : Fin (m+1) × Fin (m+1) → ℤ) (B : ℝ), 0 < B ∧
      ∀ᶠ n : ℕ in atTop,
        let z := a^((2:ℕ)^n)
        let v := evaluateAux c z (fullExtension q z)
        v ≠ 0 ∧ ‖v‖ ≤ B*‖z‖^(m*m) := by
  obtain ⟨c,hc,hvan⟩ := auxiliary_array (integralSeries q) m hm
  let F : PowerSeries ℤ :=
    ∑ p, PowerSeries.C (c p) * PowerSeries.X^p.1.val * (integralSeries q)^p.2.val
  let g (z : ℂ) := evaluateAux c z (wordSeries q z)
  have he (z : ℂ) (hz : (q:ℝ)*‖z‖ < 1) : EvalAt z F (g z) := evalAuxiliary (evalWordSeries q z hz) c
  have hbase : ∀ᶠ z : ℂ in 𝓝 0, (q:ℝ)*‖z‖ < 1 := by
    have H : ContinuousAt (fun z : ℂ => (q:ℝ)*‖z‖) 0 := by fun_prop
    apply H.eventually_lt continuousAt_const
    simp
  have heq : evalFunction F =ᶠ[𝓝 0] g := by
    filter_upwards [hbase] with z hz
    exact (he z hz).hasSum.tsum_eq
  let ρ : ℝ≥0 := ⟨(2*(q:ℝ))⁻¹, by positivity⟩
  have hqR : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr : 0 < ρ := by
    change (0:ℝ) < (2*(q:ℝ))⁻¹
    positivity
  have hrad : (q:ℝ) * ‖((ρ:ℝ):ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg ρ.coe_nonneg]
    change (q:ℝ)*(2*(q:ℝ))⁻¹ < 1
    rw [← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨B,hB,hsmall⟩ := evalFunction_small hr (he _ hrad) hvan
  have hg : AnalyticAt ℂ g 0 := by
    have hf := wordSeries_analytic q (by omega) 0 (by simp)
    have hsum : AnalyticAt ℂ
        (∑ p : Fin (m+1) × Fin (m+1), fun z : ℂ =>
          (c p:ℂ)*z^p.1.val*wordSeries q z^p.2.val) 0 :=
      Finset.analyticAt_sum _ (fun p _ =>
        (analyticAt_const.mul (analyticAt_id.pow p.1.val)).mul (hf.pow p.2.val))
    convert hsum using 1
    funext z
    simp [g,evaluateAux,Finset.sum_apply]
  obtain hne := hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (wordAux_not_eventually_zero q hq c hc)
  let X (n : ℕ) : ℂ := a^((2:ℕ)^n)
  have ht : Tendsto X atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide))
  have ht' : Tendsto X atTop (𝓝[({0}:Set ℂ)ᶜ] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun _ => pow_ne_zero _ ha0⟩
  refine ⟨c,B,hB,?_⟩
  filter_upwards [ht.eventually heq,ht.eventually hsmall,ht'.eventually hne,
    ht.eventually (fullExtension_local_origin q hq)] with n he hn hh hw
  change evaluateAux c (X n) (fullExtension q (X n)) ≠ 0 ∧
    ‖evaluateAux c (X n) (fullExtension q (X n))‖ ≤ B*‖X n‖^(m*m)
  change fullExtension q (X n) = wordSeries q (X n) at hw
  rw [hw]
  refine ⟨hh,?_⟩
  change ‖g (X n)‖ ≤ _
  rwa [← he]

/-- Unconditional transcendence at every nonzero algebraic point away from
the dyadic pole set. Uses the concrete affine recurrence, not a general
specialization hypothesis. -/
theorem every_regular_point_transcendental_direct
    (q : ℕ) (hq : 2 ≤ q) (a : ℂ) (ha : IsAlgebraic ℚ a)
    (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) (hp : ¬ dyadicPole q a) :
    Transcendental ℚ (fullExtension q a) := by
  let x (n : ℕ) : ℂ := a^((2:ℕ)^n)
  let y (n : ℕ) : ℂ := fullExtension q (x n)
  have xs (n : ℕ) : x (n+1) = x n ^ 2 := by simp [x,pow_succ (2:ℕ),pow_mul]
  have ys (n : ℕ) : y (n+1) = ((q:ℂ)*x n-1)*y n+(q:ℂ)*x n := by
    change fullExtension q (x (n+1)) = _
    rw [xs]
    apply fullExtension_functional hq
    · rw [show ‖x n‖ = ‖a‖^((2:ℕ)^n) by simp [x,norm_pow]]
      exact pow_lt_one₀ (norm_nonneg _) ha1 (by positivity)
    · intro h
      exact hp ⟨n,h⟩
  have H := transcendental_of_affine_aux (by omega : 1 ≤ q) x y xs ys
    (by simpa [x] using ha1) (by simpa [x] using ha) (wordAux_orbit q hq ha0 ha1)
  simpa [x,y] using H

#print axioms every_regular_point_transcendental_direct

theorem unbordered_limiting_probability_transcendental_direct
    (q : ℕ) (hq : 2 ≤ q) : Transcendental ℚ ((1 - ∑' i, borderMass q i : ℝ):ℂ) := by
  let a := ((q:ℂ)⁻¹)^2
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hA : IsAlgebraic ℚ a := by
    apply (isAlgebraic_iff_isIntegral).mpr
    exact ((isAlgebraic_iff_isIntegral.mp ((IsAlgebraic.inv_iff).mpr
      (isAlgebraic_natCast (R := ℚ) (A := ℂ) q))).pow 2)
  have ha0 : a ≠ 0 := pow_ne_zero _ (inv_ne_zero hqC)
  have ha1 : ‖a‖ < 1 := by
    change ‖((q:ℂ)⁻¹)^2‖ < 1
    rw [norm_pow,norm_inv,Complex.norm_natCast]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq') (by decide)
  have H := every_regular_point_transcendental_direct q hq a hA ha0 ha1 (special_point_regular q hq)
  rw [fullExtension_eq_level (by omega : 1 ≤ q) (special_point_initial q hq)] at H
  change Transcendental ℚ (wordSeries q a) at H
  rw [value_at_special_point q hq] at H
  intro hh
  have HI := (isAlgebraic_iff_isIntegral (K := ℚ)).mp hh
  have HH := (isIntegral_one (R := ℚ) (B := ℂ)).sub HI
  apply H
  apply isAlgebraic_iff_isIntegral.mpr
  push_cast at HH
  rw [Complex.ofReal_tsum]
  simpa using HH

#print axioms unbordered_limiting_probability_transcendental_direct
end KiwiLean.Wave44_5
