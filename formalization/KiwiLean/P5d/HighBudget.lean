import KiwiLean.P5d.HighWindowMoment

/-! The sum over patterns. We charge (r+1)^p to a single witness
window and pay only B^(2r) gap choices and B^(r+1) window choices. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {d n p M L A B r : ℕ} {R β : ℝ} {w : Span}
    {g : Finset Span} {Ω : Type} [MeasurableSpace Ω]
    {X : Ω → ℕ → VectorD d} {μ : Measure Ω} [IsProbabilityMeasure μ]

def bill (A B L p M : ℕ) (R : ℝ) (X : Ω → ℕ → VectorD d) (ω : Ω) :=
  ∑ r ∈ range d, ∑ g ∈ groups B L r, ∑ w ∈ windows A B g, cost p M R g w X ω

theorem bill_int (h : Measurable X) (hp : 0 < p) (A B L M : ℕ) (R : ℝ) :
    Integrable (bill A B L p M R X) μ :=
  integrable_finsetSum _ (fun _ _ ↦ integrable_finsetSum _ (fun g _ ↦
    integrable_finsetSum _ (fun w _ ↦ cost_integrable h hp M R g w)))

theorem bill_eq (h : Measurable X) (hp : 0 < p) (A B L M : ℕ) (R : ℝ) :
    (∫ ω, bill A B L p M R X ω ∂μ) =
      ∑ r ∈ range d, ∑ g ∈ groups B L r, ∑ w ∈ windows A B g,
        ∫ ω, cost p M R g w X ω ∂μ := by
  unfold bill
  rw [integral_finsetSum _ (fun _ _ ↦ integrable_finsetSum _ (fun g _ ↦
    integrable_finsetSum _ (fun w _ ↦ cost_integrable (μ := μ) h hp M R g w)))]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ (fun g _ ↦
    integrable_finsetSum _ (fun w _ ↦ cost_integrable (μ := μ) h hp M R g w))]
  exact sum_congr rfl fun g _ ↦ integral_finsetSum _
    (fun w _ ↦ cost_integrable h hp M R g w)

theorem one_cost (h : WalkIID X μ) (hp : 0 < p) (hA : 0 < A)
    (hβ : 0 ≤ β) (hg : g ∈ groups B L r) (hw : w ∈ windows A B g)
    (hb : μ.real (X ⁻¹' gaps M R g) ≤ β^r) :
    (∫ ω, cost p M R g w X ω ∂μ) ≤
      ((2:ℝ)^p*β)^r * moment X μ p (A*M) := by
  have hh := groups_iff.mp hg
  have hs := windows_safe hA hw
  have hl : length M w ≤ A*M := Nat.mul_le_mul_right M
    (by have := hs.2.1; omega : w.2+1-w.1 ≤ A)
  have he : (r:ℝ)+1 ≤ (2:ℝ)^r := by
    exact_mod_cast (show r+1 ≤ 2^r from Nat.lt_two_pow_self)
  rw [window_moment h hp hh.2 hs,hh.1,mul_pow,← pow_mul,
    Nat.mul_comm p r,pow_mul,mul_assoc (((2:ℝ)^r)^p)]
  have hm := moment_mono (μ := μ) h.measurable hp hl
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) he p)
    (mul_le_mul hb hm (moment_nonneg _ _ _ _) (by positivity))
    (mul_nonneg measureReal_nonneg (moment_nonneg _ _ _ _)) (by positivity)

theorem sum_budget {T : Type} (s : Finset T) {f : T → ℝ} {u : ℕ} {c : ℝ}
    (hu : s.card ≤ u) (hc : 0 ≤ c) (hf : ∀ i ∈ s, f i ≤ c) :
    ∑ i ∈ s, f i ≤ (u:ℝ) * c := by
  have he := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hc)

theorem bill_bound (h : WalkIID X μ) (hp : 0 < p) (hA : 0 < A) (hB : 0 < B)
    (hβ : 0 ≤ β) (hgood : (2:ℝ)^p*(B:ℝ)^4*β ≤ 1/2)
    (hb : ∀ r g, g ∈ groups B L r → μ.real (X ⁻¹' gaps M R g) ≤ β^r) :
    (∫ ω, bill A B L p M R X ω ∂μ) ≤ 2*B*moment X μ p (A*M) := by
  let C := moment X μ p (A*M)
  have hC : 0 ≤ C := moment_nonneg _ _ _ _
  have hq : (B:ℝ)^3 * (2^p*β) ≤ 1/2 := by
    have hh := pow_le_pow_right₀ (by exact_mod_cast hB : (1:ℝ) ≤ B)
      (by decide : 3 ≤ 4)
    linarith only [hgood,mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℝ)^p*β by positivity)]
  have he (r : ℕ) :
      (∑ g ∈ groups B L r, ∑ w ∈ windows A B g,
        ∫ ω, cost p M R g w X ω ∂μ) ≤ (1/2:ℝ)^r * ((B:ℝ)*C) := by
    have hc (g : Finset Span) (hg : g ∈ groups B L r) :
        (∑ w ∈ windows A B g, ∫ ω, cost p M R g w X ω ∂μ) ≤
          ((B*B^r:ℕ):ℝ) * (((2:ℝ)^p*β)^r * C) := by
      have hh := windows_card hB A g
      rw [(groups_iff.mp hg).1] at hh
      exact sum_budget _ hh (by positivity)
        (fun _ hw ↦ one_cost h hp hA hβ hg hw (hb r g hg))
    refine le_trans (sum_budget _ (groups_card B L r) (by positivity) hc) ?_
    have ht := pow_le_pow_left₀ (by positivity) hq r
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (show 0 ≤ (B:ℝ)*C by positivity))
    push_cast
    rw [mul_pow ((B:ℝ)^3),← pow_mul (B:ℝ) 3 r,← pow_mul (B:ℝ) 2 r,
      Nat.mul_comm 3 r,Nat.mul_comm 2 r,pow_mul (B:ℝ) r 3,pow_mul (B:ℝ) r 2]
    exact le_of_eq (by ring)
  have hal (k : ℕ) : (∑ i ∈ range k, (1/2:ℝ)^i) + 2*(1/2:ℝ)^k = 2 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ,pow_succ]
      linarith only [ih]
  rw [bill_eq h.measurable hp]
  refine (sum_le_sum (fun r _ ↦ he r)).trans ?_
  rw [← sum_mul]
  have hle : (∑ i ∈ range d, (1/2:ℝ)^i) ≤ 2 :=
    by linarith only [hal d,show 0 ≤ (1/2:ℝ)^d by positivity]
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (mul_assoc _ _ _).symm

#print axioms bill_bound
end
end KiwiLean.P5d.High
