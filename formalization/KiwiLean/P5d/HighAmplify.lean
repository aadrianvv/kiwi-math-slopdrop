import KiwiLean.P5d.HighBinary

/-! Amplification by disjoint windows; no independence between
different levels or between maximizing chains is used. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
noncomputable section

variable {d n m u q : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {X : Ω → ℕ → VectorD d} {μ : Measure Ω}
    [IsProbabilityMeasure μ]

theorem power_half {p : ℝ} (hp' : p ≤ 1) (hq : 1 ≤ q*p) :
    (1-p)^q ≤ 1/2 := by
  have hh (j : ℕ) : (1+j*p)*(1-p)^j ≤ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Nat.cast_succ,mul_comm ((1-p)^j),← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr hp') j)) ih
      nlinarith only [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (sq_nonneg p)]
  have he := mul_le_mul_of_nonneg_right hq (pow_nonneg (sub_nonneg.mpr hp') q)
  linarith only [he,hh q]

theorem amplify (h : WalkIID X μ) (hq : 1 ≤ q*μ.real (X ⁻¹' scores n u)) :
    1/2 ≤ μ.real (X ⁻¹' scores (q*n) u) := by
  have he (m : ℕ) : μ.real {ω | strictLis m (X ω) < u} =
      1 - μ.real (X ⁻¹' scores m u) := by
    rw [show {ω | strictLis m (X ω) < u} = (X ⁻¹' scores m u)ᶜ by ext; simp [scores]]
    exact probReal_compl_eq_one_sub ((scores_local m u).measurable.preimage h.measurable)
  have hh := (strict_wordScore d).lower_power h.word strict_shift_le n u q
  rw [he,he] at hh
  have hr := hh.trans (power_half measureReal_le_one hq)
  linarith only [hr]

theorem binary_step (h : WalkIID X μ) {R : ℝ}
    (hp : 1/2 ≤ μ.real (X ⁻¹' scores n u))
    (hr : μ.real (X ⁻¹' (excursionOK n R)ᶜ) ≤ 1/4)
    (hj : 16 ≤ q * μ.real (X ⁻¹' jump m (3*R))) :
    1/2 ≤ μ.real (X ⁻¹' scores (q*(n+m+n)) (2*u)) := by
  apply amplify h
  have hh := mul_le_mul_of_nonneg_left (pair_mass (m := m) h hp hr) (Nat.cast_nonneg q)
  linarith only [hj,hh]

def ratio (q D : ℕ) := q*(1+D+1)

theorem binary_bound (h : WalkIID X μ) {D : ℕ}
    (hq : 0 < q)
    (hr : ∀ n : ℕ, 0 < n → ∃ R : ℝ,
      μ.real (X ⁻¹' (excursionOK n R)ᶜ) ≤ 1/4 ∧
        16 ≤ q * μ.real (X ⁻¹' jump (D*n) (3*R))) (j : ℕ) :
    1/2 ≤ μ.real (X ⁻¹' scores (ratio q D ^ j) (2^j)) := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,show X ⁻¹' scores 1 1 = Set.univ from
      Set.eq_univ_of_forall (fun ω ↦ strict_nonempty one_pos (X ω)),probReal_univ]
    norm_num
  | succ j ih =>
    have hp : 0 < ratio q D ^ j := by unfold ratio; positivity
    obtain ⟨R,hR,hJ⟩ := hr _ hp
    rw [pow_succ',pow_succ',show ratio q D * ratio q D ^ j =
      q * (ratio q D ^ j + D*(ratio q D ^ j) + ratio q D ^ j) by
        unfold ratio; ring]
    exact binary_step h ih hR hJ

theorem binary_mean (h : WalkIID X μ) {D : ℕ}
    (hq : 0 < q)
    (hr : ∀ n : ℕ, 0 < n → ∃ R : ℝ,
      μ.real (X ⁻¹' (excursionOK n R)ᶜ) ≤ 1/4 ∧
        16 ≤ q * μ.real (X ⁻¹' jump (D*n) (3*R))) (j : ℕ) :
    (2:ℝ)^j / 2 ≤ wordMean strictLis X μ (ratio q D ^ j) := by
  have hh := ((strict_wordScore d).restart (h.word (ratio q D ^ j))).markov (2^j)
  have hj := mul_le_mul_of_nonneg_left (binary_bound h hq hr j) (Nat.cast_nonneg (2^j))
  have hb := hj.trans hh
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_one_div] at hb
  exact hb

#print axioms binary_mean
end
end KiwiLean.P5d.High
