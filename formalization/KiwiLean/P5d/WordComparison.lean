import KiwiLean.P5d.WordMean
import KiwiLean.P5d.TailMoment
import KiwiLean.P5a.GeometricAE

/-! Uniform geometric comparison to the mean and the consequent dyadic
almost-sure comparison. The scalar P5a Borel-Cantelli lemma is reused. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset Filter Real
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {Z R : ℕ → Ω → ℕ}

theorem Restart.reverse_exact (h : Restart μ n Z R) (u : ℕ) :
    countMean μ (Z n) ≤ u + μ.real (reaches Z u n) * countMean μ (Z n) := by
  calc
    _ = _ := h.mean_layers (Nat.le_add_left n u)
    _ = (∑ i ∈ range u, μ.real (reaches Z (i+1) n)) +
        ∑ i ∈ range n, μ.real (reaches Z (u+i+1) n) := sum_range_add _ _ _
    _ ≤ (∑ _i ∈ range u, (1:ℝ)) +
        ∑ i ∈ range n, μ.real (reaches Z u n) * μ.real (reaches Z (i+1) n) := by
      apply add_le_add (sum_le_sum (fun _ _ ↦ measureReal_le_one))
      refine sum_le_sum (fun i _ ↦ ?_)
      rw [Nat.add_assoc]
      exact h.reach_add _ _
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum,← h.mean_layers le_rfl]

theorem Restart.quarter_bound (h : Restart μ n Z R) (hz : ∀ ω, 0 < Z n ω) :
    μ.real {ω | Z n ω < ⌈countMean μ (Z n)/4⌉₊} ≤ 1/2 := by
  let m := countMean μ (Z n)
  let u := ⌈m/4⌉₊
  by_cases hm : m ≤ 4
  · have hu : u ≤ 1 := Nat.ceil_le.mpr (by push_cast; linarith)
    have he : {ω | Z n ω < u} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun ω hw ↦ (not_lt_of_ge (hu.trans (hz ω))) hw)
    change μ.real {ω | Z n ω < u} ≤ _
    rw [he,measureReal_empty]
    norm_num
  have hp : 0 < m := by linarith
  have hu : (u:ℝ) ≤ m/2 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ m/4)
    unfold u
    linarith
  have he : {ω | Z n ω < u} = (reaches Z u n)ᶜ := by ext; simp [reaches]
  change μ.real {ω | Z n ω < u} ≤ _
  rw [he,probReal_compl_eq_one_sub (h.measurable n le_rfl u)]
  have hh : m ≤ (u:ℝ) + μ.real (reaches Z u n) * m := h.reverse_exact u
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [hu,hh]

variable {E : Type} [MeasurableSpace E] [Zero E]
    {F : ℕ → (ℕ → E) → ℕ} {X : Ω → ℕ → E}

theorem WordScore.mean_upper_tail (h : WordScore F) (hx : ∀ n, WordIID X μ n)
    (hp : ∀ i : ℕ, 0 < i → ∀ x, 0 < F i x) (hn : 0 < n) (j : ℕ) :
    μ.real {ω | (F n (X ω):ℝ) > 3*(j:ℝ)*wordMean F X μ n} ≤ (1/2:ℝ)^j := by
  have hw := tailWidth_bound (h.mean_pos (μ := μ) (hx n).measurable (hp n hn))
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans ((h.restart (hx n)).geometric j)
  intro ω hω
  change j * tailWidth (wordMean F X μ n) ≤ F n (X ω)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  have hh : 3*(j:ℝ)*wordMean F X μ n < (F n (X ω):ℝ) := hω
  linarith only [hh,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg j)]

theorem WordScore.mean_lower_tail (h : WordScore F) (hx : ∀ n, WordIID X μ n)
    (hp : ∀ i : ℕ, 0 < i → ∀ x, 0 < F i x)
    (hf : ∀ i j x, F j (shiftWord i x) ≤ F (i+j) x)
    {j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    μ.real {ω | wordMean F X μ n > 8*(j:ℝ)*(F n (X ω):ℝ)} ≤ (1/2:ℝ)^j := by
  let m := n/j
  have hm : 0 < m := Nat.div_pos hn hj
  have hnm : n ≤ (2*j)*m := by
    have hi := Nat.mod_lt n (show 0 < j from hj)
    have he : n%j+j*m = n := Nat.mod_add_div _ _
    have hl := Nat.le_mul_of_pos_right j hm
    rw [mul_assoc,two_mul]
    omega
  have hM : wordMean F X μ n ≤ 2*(j:ℝ)*wordMean F X μ m := by
    refine (h.mean_mono (hx n).measurable hnm).trans ?_
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using h.mean_mul hx (2*j) m
  let u := ⌈wordMean F X μ m / 4⌉₊
  have hi : μ.real {ω | F m (X ω) < u} ≤ 1/2 :=
    (h.restart (hx m)).quarter_bound (fun ω ↦ hp m hm (X ω))
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans ((h.lower_power hx hf m u j).trans
    (pow_le_pow_left₀ measureReal_nonneg hi _))
  intro ω hω
  change F (j*m) (X ω) < u
  apply Nat.lt_ceil.mpr
  have hjm : j*m ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n j
  refine lt_of_le_of_lt (Nat.cast_le.mpr (h.mono hjm (X ω))) ?_
  have hw : 8*(j:ℝ)*(F n (X ω):ℝ) < wordMean F X μ n := hω
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (8:ℝ)*j)
  linarith only [hw,hM]

theorem WordScore.ae_comparison (h : WordScore F) (hx : ∀ n, WordIID X μ n)
    (hp : ∀ i : ℕ, 0 < i → ∀ x, 0 < F i x)
    (hf : ∀ i j x, F j (shiftWord i x) ≤ F (i+j) x) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop,
      wordMean F X μ (2^m) ≤ 8 * (⌈6 * log (m:ℝ)⌉₊:ℝ) * (F (2^m) (X ω):ℝ) ∧
      (F (2^m) (X ω):ℝ) ≤ 3 * (⌈6 * log (m:ℝ)⌉₊:ℝ) * wordMean F X μ (2^m) :=
  KiwiLean.P5a.ae_dyadic_geometric (fun m ω ↦ (F (2^m) (X ω):ℝ))
    (fun m ↦ wordMean F X μ (2^m))
    (fun _ j _ ↦ h.mean_upper_tail hx hp (by positivity) j)
    (fun _ _ hj hn ↦ h.mean_lower_tail hx hp hf hj hn)

#print axioms Restart.quarter_bound
#print axioms WordScore.ae_comparison
end
end KiwiLean.P5d
