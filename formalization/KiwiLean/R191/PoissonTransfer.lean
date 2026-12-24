import KiwiLean.R191.PoissonLaw
import KiwiLean.R191.WetComparison

/-!
# R191 §5: uniform Poisson variance transfer

We combine the Poisson Poincaré argument with the same dyadic estimate
used in the binomial case. All counts n ≥ r/8 are treated simultaneously,
where r is the intensity. For n < r/8 an exact change to intensity r/2
absorbs even the crude bound 2^n for the face count. No polynomial
growth estimate, asymptotic tail theorem or de-Poissonization premise
is required.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

noncomputable section

namespace KiwiLean.R191

variable {α : Type*} [MeasurableSpace α] {n a d : ℕ} {r : ℝ≥0}

theorem gainEnergy_le_envelope (μ : Measure α) [IsProbabilityMeasure μ]
    {F : Set α → ℝ} (hb : SampleEnvelope F) (n : ℕ) :
    gainEnergy μ F n ≤ 9 * (4:ℝ)^n := by
  have hg (z : α × (Fin n → α)) : gain F n z ^ 2 ≤ 9 * (4:ℝ)^n := by
    have hu := hb (n+1) (Fin.cons z.1 z.2)
    have hv := hb n z.2
    simp only [sample,Fin.range_cons,pow_succ] at hu
    have h : |gain F n z| ≤ 3 * (2:ℝ)^n := by
      refine (abs_sub _ _).trans ?_
      exact (add_le_add hu hv).trans_eq (by ring)
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq ?_
    rw [mul_pow,← pow_mul,Nat.mul_comm n,pow_mul]
    norm_num
  have hi := integral_mono_of_nonneg
    (μ := μ.prod (iid μ n)) (.of_forall fun z => sq_nonneg (gain F n z))
    (integrable_const (9 * (4:ℝ)^n)) (.of_forall hg)
  simpa only [gainEnergy,integral_const,probReal_univ,one_smul] using hi

private theorem poisson_low_count (hn : (n:ℝ) < (r:ℝ)/8) :
    poissonWeight r n * 4^n ≤ Real.exp (-((r:ℝ)/8)) * poissonWeight (r/2) n := by
  have e : (8:ℝ)^n ≤ Real.exp ((n:ℝ) * 3) := by
    rw [Real.exp_nat_mul]
    have h : (8:ℝ) ≤ Real.exp 3 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1)
        (Real.add_one_le_exp 1) 3
      rw [← Real.exp_nat_mul] at hh
      norm_num at hh
      exact hh
    exact pow_le_pow_left₀ (by norm_num) h _
  calc
    _ = (Real.exp (-((r:ℝ)/2)) * (8:ℝ)^n) * poissonWeight (r/2) n := by
      unfold poissonWeight
      rw [NNReal.coe_div,NNReal.coe_ofNat]
      calc
        _ = Real.exp (-(r:ℝ)) * ((r:ℝ)*4)^n / n.factorial := by rw [mul_pow]; ring
        _ = _ := by
          rw [show -(r:ℝ) = -((r:ℝ)/2) + -((r:ℝ)/2) by ring,
            show (r:ℝ)*4 = 8*((r:ℝ)/2) by ring,Real.exp_add,mul_pow]
          ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (poissonWeight_nonneg _ _)
      refine (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith

/-- Absorption cost of the low-count tail. -/
def poissonTailFactor (a : ℕ) : ℝ :=
  9 * ((2*a+1).factorial : ℝ) * 8^(2*a+1)

private theorem poisson_absorb {w : ℝ} (a : ℕ) (hr : 0 < (r:ℝ)) (hw : 1/(r:ℝ) ≤ w) :
    9 * Real.exp (-((r:ℝ)/8)) ≤ poissonTailFactor a / ((r:ℝ)^a)^2 * w := by
  have he (k : ℕ) :
      (r:ℝ)^k * Real.exp (-((r:ℝ)/8)) ≤ (k.factorial : ℝ) * 8^k := by
    calc
      _ = 2^k * (((r:ℝ)/2)^k * Real.exp (-(((r:ℝ)/2)/4))) := by
        rw [← mul_assoc,← mul_pow]
        ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left
          (power_exp_quarter_le k (show 0 ≤ (r:ℝ)/2 by positivity))
          (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq ?_
        rw [mul_left_comm,← mul_pow]
        norm_num
  unfold poissonTailFactor
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  have h := he (2*a+1)
  rw [pow_succ,Nat.mul_comm 2 a,pow_mul] at h
  field_simp
  convert h using 1 <;> ring_nf

variable {K : Set (Ambient d)} {F : Set (Ambient d) → ℝ} {b : ℝ}

/-- The uniform large-count coefficient. -/
def poissonCentralFactor (d a : ℕ) (b : ℝ) :=
  4 * shellFactor d * visibleFactor d * (wetFactor d * 8^d) * (b*8^a)^2

theorem poissonCentralFactor_nonneg (d a : ℕ) (b : ℝ) :
    0 ≤ poissonCentralFactor d a b := by
  have := shellFactor_nonneg d
  have := visibleFactor_nonneg d
  have := wetFactor_pos d
  unfold poissonCentralFactor
  positivity

theorem wetVolume_mono (hvol : volume K = 1) {s t : ℝ} (hst : s ≤ t) :
    wetVolume K s ≤ wetVolume K t := by
  refine measureReal_mono ?_ (measure_ne_top_of_subset (wetPart_subset volume K _) (by simp [hvol]))
  rintro x ⟨C,⟨hc,hp⟩,hx⟩
  exact ⟨C,⟨hc.trans (ENNReal.ofReal_le_ofReal hst),hp⟩,hx⟩

private theorem poisson_large_count (hd : 2 ≤ d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hr : 1 ≤ (r:ℝ)) (hb : 0 ≤ b)
    (hn : 4*d ≤ n) (hnr : (r:ℝ)/8 ≤ n) (hF : ∀ i, Regular F i)
    (hchange : ShellChange K F n a b) :
    gainEnergy (volume.restrict K) F n ≤
      poissonCentralFactor d a b / ((r:ℝ)^a)^2 * wetVolume K (1/r) := by
  let : IsProbabilityMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  have hr₀ : 0 < (r:ℝ) := zero_lt_one.trans_le hr
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hL := wetFactor_pos d
  have hW : 0 ≤ wetVolume K (1/r) := measureReal_nonneg
  have hw (j : ℕ) (_ : j ∈ range (n+1)) :
      wetVolume K ((2:ℝ)^j/n) ≤ wetFactor d * 8^d * ((2:ℝ)^j)^d * wetVolume K (1/r) := by
    have hu : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hm : (2:ℝ)^j/n ≤ 8*2^j/(r:ℝ) := by
      rw [div_le_div_iff₀ hn₀ hr₀,mul_comm (8:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (wetVolume_mono hvol hm).trans ?_
    have h := wetComparison_auto hd hK hc hvol hr (8*2^j) (by linarith)
    rwa [mul_pow,← mul_assoc] at h
  have he := dyadic_gain_bound _ d (n+1) (gain F n) (visibleShell K n)
    (fun j => wetVolume K ((2:ℝ)^j/n)) (visibleFactor_nonneg d)
    (by positivity : 0 ≤ wetFactor d * 8^d) hW
    ((hF _).integrable_gain_sq (hF _) _) (fun j _ => visibleShell_integrable_sq hK hvol n j)
    hchange hw (fun j _ => visibleShell_moment (by omega) hK hc hvol hn j)
  have hq : b/(n:ℝ)^a ≤ b*8^a / (r:ℝ)^a := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le (by linarith) _) hb
  have hS := shellFactor_nonneg d
  have hV := visibleFactor_nonneg d
  refine he.trans ?_
  unfold poissonCentralFactor
  rw [mul_div_assoc,← div_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) (by positivity)) hW

/-- The factor 2 comes from the two parts of total variance. -/
def poissonFactor (d a : ℕ) (b : ℝ) :=
  2 * (poissonCentralFactor d a b + poissonTailFactor a)

theorem poissonFactor_pos (d a : ℕ) (b : ℝ) : 0 < poissonFactor d a b := by
  have hc := poissonCentralFactor_nonneg d a b
  have ht : 0 < poissonTailFactor a := by
    have : 0 < ((2*a+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    unfold poissonTailFactor
    positivity
  exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hc ht)

/-- Transfer an a.e. deterministic shell estimate to the Poisson law.
The constants are independent of K, the intensity and the statistic. -/
theorem poisson_variance_of_shellChange (hd : 2 ≤ d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hr : 32 * (d:ℝ) ≤ (r:ℝ)) (hb : 0 ≤ b)
    (hF : ∀ i, Regular F i) (hbound : SampleEnvelope F)
    (hchange : ∀ n, 4*d ≤ n → ShellChange K F n a b) :
    variance id (poissonLaw (volume.restrict K) F r) ≤
      poissonFactor d a b * ((r:ℝ) / ((r:ℝ)^a)^2) * wetVolume K (1/r) := by
  let : IsProbabilityMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  have hr' : 1 ≤ (r:ℝ) := by linarith [show 2 ≤ (d:ℝ) by exact_mod_cast hd]
  have hr₀ := zero_lt_one.trans_le hr'
  have hw := wetVolume_lower (by omega) hK hvol (show 0 ≤ 1/(r:ℝ) by positivity)
    ((div_le_one hr₀).mpr hr')
  have hw₀ : 0 ≤ wetVolume K (1/r) := measureReal_nonneg
  let C := poissonCentralFactor d a b / ((r:ℝ)^a)^2 * wetVolume K (1/r)
  let D := poissonTailFactor a / ((r:ℝ)^a)^2 * wetVolume K (1/r)
  have hc₀ : 0 ≤ C := mul_nonneg (div_nonneg (poissonCentralFactor_nonneg _ _ _)
    (sq_nonneg _)) hw₀
  have hd₀ : 0 ≤ D := by unfold D poissonTailFactor; positivity
  have hpt (n : ℕ) : poissonWeight r n * gainEnergy (volume.restrict K) F n ≤
      poissonWeight r n * C + poissonWeight (r/2) n * D := by
    rcases lt_or_ge (n:ℝ) ((r:ℝ)/8) with hn | hn
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (poissonWeight_nonneg _ _) hc₀))
      calc
        _ ≤ poissonWeight r n * (9 * 4^n) :=
          mul_le_mul_of_nonneg_left (gainEnergy_le_envelope _ hbound n) (poissonWeight_nonneg _ _)
        _ = 9 * (poissonWeight r n * 4^n) := by ring
        _ ≤ 9 * (Real.exp (-((r:ℝ)/8)) * poissonWeight (r/2) n) :=
          mul_le_mul_of_nonneg_left (poisson_low_count hn) (by norm_num)
        _ = poissonWeight (r/2) n * (9 * Real.exp (-((r:ℝ)/8))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (poisson_absorb a hr₀ hw) (poissonWeight_nonneg _ _)
    · have hnd : 4*d ≤ n := by exact_mod_cast (show 4*(d:ℝ) ≤ n by linarith)
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (poissonWeight_nonneg _ _) hd₀))
      exact mul_le_mul_of_nonneg_left
        (poisson_large_count hd hK hc hvol hr' hb hnd hn hF (hchange n hnd))
        (poissonWeight_nonneg _ _)
  have hsum (N : ℕ) : (∑ i ∈ range N, poissonWeight r i *
      gainEnergy (volume.restrict K) F i) ≤ C + D := by
    refine (sum_le_sum (s := range N) fun i _ => hpt i).trans ?_
    rw [sum_add_distrib,← sum_mul,← sum_mul]
    exact add_le_add (mul_le_of_le_one_left hc₀ (poissonWeight_partial_le _ _))
      (mul_le_of_le_one_left hd₀ (poissonWeight_partial_le _ _))
  refine (poisson_variance_of_energy _ r hF hbound hsum).trans_eq ?_
  unfold C D poissonFactor
  ring

end KiwiLean.R191
