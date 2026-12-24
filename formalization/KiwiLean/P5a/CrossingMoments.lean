import KiwiLean.P5a.Scale

/-! A finite-horizon transfer from an ordered collection of crossing
windows to a lower bound for the mean LIS. Hit counts can be arbitrarily
dependent, and the sample clock can depend on all the hits. -/
namespace KiwiLean.P5a.Crossing
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

/-- Only indices with nonzero weight need a witness in their window.
Time and height order are independent of multiplicities in a window. -/
structure Packing (x H : ℕ → ℝ) (N τ : ℕ) (D : ℝ) : Prop where
  cover : ∃ t : ℕ → ℕ, (∀ i < N, H i ≠ 0 → t i < τ) ∧
    ∀ i j, i < j → j < N → H i ≠ 0 → H j ≠ 0 →
      t i < t j ∧ walk x (t i) ≤ walk x (t j)
  cap : (((range N).filter (fun i ↦ H i ≠ 0)).card : ℝ) ≤ D

variable {x H : ℕ → ℝ} {D : ℝ} {N τ m : ℕ}

theorem Packing.count (h : Packing x H N τ D) (hm : τ ≤ m) :
    ((range N).filter (fun i ↦ H i ≠ 0)).card ≤ lis m x := by
  obtain ⟨t,ht,ho⟩ := h.cover
  let s := (range N).filter (fun i ↦ H i ≠ 0)
  have he : StrictMonoOn t (s : Set ℕ) := by
    intro i hi j hj hij
    exact (ho i j hij (mem_range.mp (mem_filter.mp hj).1)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2).1
  change s.card ≤ _
  rw [← card_image_of_injOn he.injOn]
  apply card_le_lis
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr ((ht i (mem_range.mp (mem_filter.mp hi).1)
      (mem_filter.mp hi).2).trans_le hm)
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (ho i j hij (mem_range.mp (mem_filter.mp hj).1)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2).2
  · subst j
    exact le_rfl
  · exact (not_lt.mpr hab (he hj hi hij)).elim

/-- Linearize the second-moment method before integrating. The final
term pays for late crossings pointwise, avoiding stopping hypotheses. -/
theorem Packing.moment (h : Packing x H N τ D) (hm : 0 < m) (a b : ℝ) :
    2*a*b * (∑ i ∈ range N, H i) - a^2 * (∑ i ∈ range N, H i ^ 2) ≤
      b^2 * ((lis m x : ℝ) + D / m * τ) := by
  let s := (range N).filter (fun i ↦ H i ≠ 0)
  have hp : (s.card : ℝ) ≤ D := h.cap
  have hd : 0 ≤ D := (Nat.cast_nonneg _).trans hp
  have hcnt : (s.card : ℝ) ≤ (lis m x : ℝ) + D / m * τ := by
    by_cases hle : τ ≤ m
    · exact (Nat.cast_le.mpr (h.count hle)).trans (le_add_of_nonneg_right (by positivity))
    have ht : (m:ℝ) ≤ τ := Nat.cast_le.mpr (le_of_not_ge hle)
    refine hp.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    exact (div_mul_cancel₀ D (by positivity : (m:ℝ) ≠ 0)).symm.le.trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcnt (sq_nonneg _))
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range N, if H i ≠ 0 then b^2 else 0 := by
      refine sum_le_sum fun i _ ↦ ?_
      by_cases hi : H i = 0
      · simp [hi]
      rw [ite_eq_left hi]
      linarith only [sq_nonneg (b - a * H i)]
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} {X : ℕ → Ω → ℝ}
  {a b d c L : ℝ} {n k : ℕ}

/-- A coupling on any auxiliary probability space. For applications H
counts in-bin observations before exit and τ bounds the last sample
index plus one. Only the aggregate (not conditional) moments are used. -/
structure Estimate (ν : Measure Ξ) (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (L a b d c : ℝ) where
  Z : Ξ → ℕ → ℝ
  law : IdentDistrib Z (sample X) ν μ
  N : ℕ
  τ : Ξ → ℕ
  H : Ξ → ℕ → ℝ
  order : ∀ᵐ ω ∂ν, Packing (Z ω) (H ω) N (τ ω) (d*L)
  h₁ : Integrable (fun ω ↦ ∑ i ∈ range N, H ω i) ν
  h₂ : Integrable (fun ω ↦ ∑ i ∈ range N, H ω i ^ 2) ν
  ht : Integrable (fun ω ↦ (τ ω : ℝ)) ν
  first : a * L ≤ ∫ ω, ∑ i ∈ range N, H ω i ∂ν
  second : (∫ ω, ∑ i ∈ range N, H ω i ^ 2 ∂ν) ≤ b * L
  clock : (∫ ω, (τ ω : ℝ) ∂ν) ≤ c * n

theorem Estimate.compare [IsProbabilityMeasure μ]
    (e : Estimate ν X μ n L a b d c) (hx : IID X μ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hn : 0 < n) (hk : 0 < k) :
    a^2 * L ≤ b * ((k:ℝ) * meanLis X μ n + d * L / (k*n : ℝ) * (c*n)) := by
  let m := k*n
  let F (z : ℕ → ℝ) := (lis m z : ℝ)
  let U (ω : Ξ) := ∑ i ∈ range e.N, e.H ω i
  let V (ω : Ξ) := ∑ i ∈ range e.N, e.H ω i ^ 2
  let T (ω : Ξ) := (e.τ ω : ℝ)
  let R := d * L / (m : ℝ)
  have hm : 0 < m := Nat.mul_pos hk hn
  have hR : 0 ≤ R := div_nonneg (mul_nonneg hd hL) (Nat.cast_nonneg _)
  have hl := e.law.comp (show Measurable F from
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_lis m))
  have hi : Integrable (F ∘ e.Z) ν := hl.symm.integrable_snd (hx.integrable_lis m)
  have hu : Integrable U ν := e.h₁
  have hv : Integrable V ν := e.h₂
  have ht : Integrable T ν := e.ht
  have h := integral_mono_ae
    ((hu.const_mul (2*a*b)).sub (hv.const_mul (a^2)))
    ((hi.add (ht.const_mul R)).const_mul (b^2))
    (e.order.mono fun _ hw ↦ hw.moment hm a b)
  rw [integral_sub' (hu.const_mul _) (hv.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add' hi (ht.const_mul R),integral_const_mul,hl.integral_eq] at h
  have hfirst : a * L ≤ ∫ ω, U ω ∂ν := e.first
  have hsecond : (∫ ω, V ω ∂ν) ≤ b * L := e.second
  have htime : (∫ ω, T ω ∂ν) ≤ c * n := e.clock
  have h₀ : a^2 * L * b ≤ b^2 * ((∫ ω, (F ∘ sample X) ω ∂μ) + R * ∫ ω, T ω ∂ν) := by
    linarith only [h, mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 2*a*b),
      mul_le_mul_of_nonneg_left hsecond (sq_nonneg a)]
  have h₁ : (∫ ω, (F ∘ sample X) ω ∂μ) ≤ k * meanLis X μ n := hx.mean_mul k n
  have h₂ := h₀.trans (mul_le_mul_of_nonneg_left
    (add_le_add h₁ (mul_le_mul_of_nonneg_left htime hR)) (sq_nonneg _))
  have hr : R = d * L / (k*n : ℝ) := by simp only [R,m,Nat.cast_mul]
  rw [hr] at h₂
  apply le_of_mul_le_mul_right _ hb
  linarith only [h₂]

theorem Estimate.lower [IsProbabilityMeasure μ]
    (e : Estimate ν X μ n L a b d c) (hx : IID X μ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hn : 0 < n) (hk : 0 < k) (hbig : 2*b*d*c ≤ a^2 * k) :
    a^2 / (2*b*k) * L ≤ meanLis X μ n := by
  have h := e.compare hx ha hb hd hL hn hk
  have he : d * L / (k*n : ℝ) * (c*n) = d*L*c/k := by field_simp
  rw [he,mul_add] at h
  have htime : 2 * (b * (d*L*c/k)) ≤ a^2 * L := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hbig hL]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [h,htime]

#print axioms Packing.moment
#print axioms Estimate.lower
end
end KiwiLean.P5a.Crossing
