import KiwiLean.S0003.GumbelMoments
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! Identification of the Euler constant and convergence of the signed first moment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Gumbel
open Set Filter Real MeasureTheory Tail
open scoped Topology

theorem mean : (∫ t, value t ∂law) = Real.eulerMascheroniConstant := by
  rw [expectation, Real.eulerMascheroniConstant_eq_neg_integral_log, ← integral_neg]
  simp only [value, mul_neg, mul_comm]

lemma difference (x : ℝ) : part false x ^ (1:ℝ) - part true x ^ (1:ℝ) = x := by
  rcases le_total 0 x with h | h
  · simp [part,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · simp [part,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]

lemma signed_identity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (h : ∀ b : Bool, Integrable (fun w => part b (X w) ^ (1:ℝ)) P) :
    (∫ w, part false (X w) ^ (1:ℝ) ∂P) - (∫ w, part true (X w) ^ (1:ℝ) ∂P) =
      ∫ w, X w ∂P := by
  rw [← integral_sub (h false) (h true)]
  simp only [difference]

variable {Ω ι : Type*} [MeasurableSpace Ω] {l : Filter ι} [l.IsCountablyGenerated]
  {Q : ι → Measure Ω} [∀ i, IsProbabilityMeasure (Q i)] {X : ι → Ω → ℝ}

theorem mean_limit {a D C K : ℝ} {B L : ι → ℝ}
    (ha : 0 < a) (hd : 0 < D) (hc : 0 ≤ C)
    (m : ∀ i, Measurable (X i))
    (lim : ∀ s, Tendsto (fun i => (Q i).real {w | X i w ≤ s}) l (𝓝 (gumbelCDF s)))
    (hL : ∀ᶠ i in l, 0 < L i) (size : ∀ᶠ i in l, B i ≤ D * L i)
    (nonneg : ∀ᶠ i in l, ∀ᵐ w ∂Q i, -B i ≤ X i w)
    (left : ∀ᶠ i in l, ∀ t > 0, t ≤ B i / 2 →
      (Q i).real {w | X i w ≤ -t} ≤ C * exp (-(a*t)) + K * L i ^ (-((1:ℝ)*2)))
    (right : ∀ᶠ i in l, ∀ t > 0, (Q i).real {w | t < X i w} ≤ C * exp (-(a*t))) :
    Tendsto (fun i => ∫ w, X i w ∂Q i) l (𝓝 Real.eulerMascheroniConstant) := by
  have hp := (zero_lt_one : (0:ℝ) < 1)
  have neg := power_limit (Q := Q) true (C := max C (K * D ^ ((1:ℝ)*2))) hp
    (by positivity : 0 < a/2) m (F := fun s => gumbelCDF (-s))
    (by
      filter_upwards [hL,size,nonneg,left] with i hl h n ht
      exact left_window hd hc hp hl h n ht)
    (fun s _ => lim (-s))
  have pos := power_limit (Q := Q) false (C := C) hp ha m (F := fun s => 1 - gumbelCDF s)
    (by
      filter_upwards [right] with i h t ht
      exact (h t ht).trans (le_add_of_nonneg_right (by positivity)))
    (fun s _ => right_limit m lim s)
  have E := signed_identity (P := law) (X := value) (fun b => (part_moment b hp).1)
  rw [(part_moment false hp).2, (part_moment true hp).2, mean] at E
  rw [← E]
  refine (pos.2.sub neg.2).congr' ?_
  filter_upwards [pos.1,neg.1] with i hpos hneg
  apply signed_identity
  rintro (_|_)
  · exact hpos
  · exact hneg

#print axioms mean_limit
end KiwiLean.S0003.Gumbel
