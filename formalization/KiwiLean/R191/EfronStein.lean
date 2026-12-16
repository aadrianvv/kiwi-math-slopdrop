module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R191 §5: Efron–Stein by deletion on the product law

For an arbitrary real statistic of a finite sample **set**, the variance on
`n+1` independent draws is at most `n+1` times the second moment of the
add-one cost on `n` draws. Boundedness is only needed separately at the two
sample sizes. In particular there is no uniform-in-`n` bounded-difference
assumption. The proof uses Fubini, the one-variable variance identity and
the fact that inserting any two points in either order gives the same set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace KiwiLean.R191

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Joint law of the independent sample. -/
abbrev iid (μ : Measure α) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

/-- A statistic of the set of old points, evaluated on the sample vector. -/
def sample (F : Set α → ℝ) (n : ℕ) (u : Fin n → α) := F (Set.range u)

/-- A separate deterministic bound at each fixed size suffices. -/
structure Regular (F : Set α → ℝ) (n : ℕ) : Prop where
  meas : Measurable (sample F n)
  bounded : ∃ c : ℝ, ∀ u, ‖sample F n u‖ ≤ c

/-- Old sample on the right, fresh point on the left. -/
def gain (F : Set α → ℝ) (n : ℕ) (z : α × (Fin n → α)) :=
  F (insert z.1 (Set.range z.2)) - F (Set.range z.2)

private theorem bounded_memLp {f : α → ℝ} {μ : Measure α} [IsFiniteMeasure μ]
    (hm : Measurable f) (hb : ∃ c : ℝ, ∀ x, ‖f x‖ ≤ c) :
    MemLp f 2 μ := by
  obtain ⟨c, hc⟩ := hb
  exact MemLp.of_bound hm.aestronglyMeasurable c (.of_forall hc)

private theorem cons_preserving (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun z : α × (Fin n → α) => Fin.cons z.1 z.2)
      (μ.prod (iid μ n)) (iid μ (n + 1)) := by
  have h := (measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (n+1) => α) (fun _ => μ) 0).symm _
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq] using h

private theorem integral_cons (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ}
    (f : (Fin (n+1) → α) → ℝ) (hf : Integrable f (iid μ (n+1))) :
    (∫ y, f y ∂iid μ (n+1)) =
      ∫ x, ∫ z, f (Fin.cons x z) ∂iid μ n ∂μ := by
  have h := cons_preserving μ n
  have hm := integral_map h.aemeasurable (f := f) (by rw [h.map_eq]; exact hf.aestronglyMeasurable)
  rw [h.map_eq] at hm
  rw [hm]
  exact integral_prod _ (h.integrable_comp_of_integrable hf)

variable {F : Set α → ℝ} {n : ℕ}

private theorem Regular.meas_insert (h : Regular F (n + 1)) :
    Measurable (fun z : α × (Fin n → α) => F (insert z.1 (Set.range z.2))) := by
  have hm : Measurable (fun z : α × (Fin n → α) => (Fin.cons z.1 z.2 : Fin (n+1) → α)) := by
    refine Measurable.of_eval (fun i => ?_)
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact measurable_fst
    | succ i => simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_snd
  simpa only [Function.comp_def, sample, Fin.range_cons] using h.meas.comp hm

private theorem Regular.bound_insert (h : Regular F (n + 1)) :
    ∃ c : ℝ, ∀ z : α × (Fin n → α), ‖F (insert z.1 (Set.range z.2))‖ ≤ c := by
  obtain ⟨c, hc⟩ := h.bounded
  exact ⟨c, fun z => by simpa only [sample, Fin.range_cons] using hc (Fin.cons z.1 z.2)⟩

private theorem Regular.insert (h : Regular F (n + 1)) (x : α) :
    Regular (fun s => F (insert x s)) n := by
  obtain ⟨c, hc⟩ := h.bound_insert
  exact ⟨h.meas_insert.comp measurable_prodMk_left, c, fun y => hc (x,y)⟩

theorem Regular.integrable_gain_sq (h₁ : Regular F (n+1)) (h₀ : Regular F n)
    (μ : Measure α) [IsProbabilityMeasure μ] :
    Integrable (fun z => gain F n z ^ 2) (μ.prod (iid μ n)) := by
  have h : MemLp (fun z : α × (Fin n → α) => sample F n z.2) 2 (μ.prod (iid μ n)) := by
    obtain ⟨c, hc⟩ := h₀.bounded
    exact bounded_memLp (h₀.meas.comp measurable_snd) ⟨c, fun z => hc z.2⟩
  exact ((bounded_memLp h₁.meas_insert h₁.bound_insert).sub h).integrable_sq

/-- One step of variance tensorization. Average the bound `B x` on the
remaining variables, then pay the mean-square error of predicting `f(x,y)`
by a function of `y` alone. -/
theorem variance_product_step (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α × β → ℝ) (g : β → ℝ) (B : α → ℝ)
    (hf : Measurable f) (hfb : ∃ c, ∀ z, ‖f z‖ ≤ c)
    (hg : Measurable g) (hgb : ∃ c, ∀ y, ‖g y‖ ≤ c)
    (hi : Integrable B μ)
    (hB : ∀ x, variance (fun y => f (x,y)) ν ≤ B x) :
    variance f (μ.prod ν) ≤ (∫ x, B x ∂μ) +
      ∫ z, (f z - g z.2)^2 ∂μ.prod ν := by
  have hF : MemLp f 2 (μ.prod ν) := bounded_memLp hf hfb
  have hG : MemLp g 2 ν := bounded_memLp hg hgb
  have hG' : MemLp (fun z : α × β => g z.2) 2 (μ.prod ν) := by
    obtain ⟨c,hc⟩ := hgb
    exact bounded_memLp (hg.comp measurable_snd) ⟨c, fun z => hc z.2⟩
  have hD : Integrable (fun z => (f z - g z.2)^2) (μ.prod ν) :=
    (hF.sub hG').integrable_sq
  let b := ∫ y, g y ∂ν
  have step (x : α) : (∫ y, f (x,y)^2 ∂ν) ≤
      B x + (∫ y, (f (x,y) - g y)^2 ∂ν) + (2*b)*(∫ y, f (x,y) ∂ν) - b^2 := by
    have hX : MemLp (fun y => f (x,y)) 2 ν := by
      obtain ⟨c,hc⟩ := hfb
      exact bounded_memLp (hf.comp measurable_prodMk_left) ⟨c, fun y => hc (x,y)⟩
    have v := hB x
    rw [variance_eq_sub hX] at v
    have t := variance_nonneg ((fun y => f (x,y)) - g) ν
    rw [variance_eq_sub (hX.sub hG)] at t
    simp only [Pi.pow_apply, Pi.sub_apply] at v t
    rw [integral_sub (hX.integrable one_le_two) (hG.integrable one_le_two)] at t
    dsimp [b]
    linarith
  have hL : Integrable (fun x => ∫ y, f (x,y)^2 ∂ν) μ := hF.integrable_sq.integral_prod_left
  have hR : Integrable (fun x => ∫ y, (f (x,y) - g y)^2 ∂ν) μ := hD.integral_prod_left
  have hM : Integrable (fun x => ∫ y, f (x,y) ∂ν) μ :=
    (hF.integrable one_le_two).integral_prod_left
  have bound := integral_mono hL
    (((hi.add hR).add (hM.const_mul (2*b))).sub (integrable_const (b^2))) step
  rw [integral_sub' ((hi.add hR).add (hM.const_mul (2*b))) (integrable_const _),
    integral_add' (hi.add hR) (hM.const_mul _), integral_add' hi hR, integral_const_mul,
    integral_const, probReal_univ, one_smul] at bound
  rw [variance_eq_sub hF]
  simp only [Pi.pow_apply]
  rw [integral_prod _ hF.integrable_sq, integral_prod _ (hF.integrable one_le_two),
    integral_prod _ hD]
  linarith [sq_nonneg ((∫ x, ∫ y, f (x,y) ∂ν ∂μ) - b)]

/-- **Efron–Stein by deletion**, for statistics of the unordered iid sample.
No independence or conditional-variance estimate is a premise. -/
theorem efronStein (μ : Measure α) [IsProbabilityMeasure μ]
    (h₁ : Regular F (n+1)) (h₀ : Regular F n) :
    variance (sample F (n+1)) (iid μ (n+1)) ≤
      ((n : ℝ)+1) * ∫ z, gain F n z ^ 2 ∂μ.prod (iid μ n) := by
  induction n generalizing F with
  | zero =>
    have hp := (cons_preserving μ 0).variance_fun_comp h₁.meas.aemeasurable
    simp only [sample, Fin.range_cons] at hp
    rw [← hp, ← variance_sub_const h₁.meas_insert.aestronglyMeasurable (F ∅)]
    have hb := variance_le_expectation_sq (μ := μ.prod (iid μ 0))
      (X := fun z : α × (Fin 0 → α) => F (insert z.1 (Set.range z.2)) - F ∅)
      ((h₁.meas_insert.sub (measurable_const (a := F ∅))).aestronglyMeasurable)
    simpa only [gain, Pi.pow_apply, Set.range_eq_empty, Nat.cast_zero, zero_add, one_mul] using hb
  | succ n ih =>
    let D (y : Fin (n+1) → α) := ∫ v, gain F (n+1) (v,y)^2 ∂μ
    have hg := h₁.integrable_gain_sq h₀ μ
    have hd : Integrable D (iid μ (n+1)) := hg.integral_prod_right
    let B (x : α) := ((n : ℝ)+1) * ∫ z, D (Fin.cons x z) ∂iid μ n
    have hB : Integrable B μ :=
      ((cons_preserving μ n).integrable_comp_of_integrable hd).integral_prod_left.const_mul _
    have hs (x : α) : variance (fun y : Fin (n+1) → α => F (insert x (Set.range y)))
        (iid μ (n+1)) ≤ B x := by
      have h := ih (h₁.insert x) (h₀.insert x)
      rw [integral_prod_symm _ ((h₁.insert x).integrable_gain_sq (h₀.insert x) μ)] at h
      unfold sample at h
      simpa only [B, D, gain, Fin.range_cons, Set.insert_comm] using h
    have h := variance_product_step μ (iid μ (n+1)) _ _ B h₁.meas_insert h₁.bound_insert
      h₀.meas h₀.bounded hB hs
    have hp := (cons_preserving μ (n+1)).variance_fun_comp h₁.meas.aemeasurable
    simp only [sample, Fin.range_cons] at hp
    rw [← hp]
    have hb : (∫ x, B x ∂μ) = ((n:ℝ)+1) *
        ∫ z, gain F (n+1) z ^ 2 ∂μ.prod (iid μ (n+1)) := by
      dsimp only [B]
      rw [integral_const_mul, ← integral_cons μ D hd, integral_prod_symm _ hg]
    rw [hb] at h
    refine le_trans h ?_
    simp only [sample, gain, Nat.cast_succ]
    exact le_of_eq (by ring)

end KiwiLean.R191
