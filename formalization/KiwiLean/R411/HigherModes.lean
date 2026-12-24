import KiwiLean.R411.KernelTransform

/-! # Constructing the higher modes of the fundamental solution

The differential equation closes the span of the first `n+1` derivatives
under differentiation on the open half-line. Thus the existence of the
higher signed modes, their regularity, and the first test all follow
from the fundamental solution with finite first moments below order `n`.
-/

namespace KiwiLean.R411.FundamentalSolution

open MeasureTheory Set Filter
open scoped Topology

variable {n : ℕ} {g : ℕ → ℝ → ℝ}

/-- The top derivative is determined by the lower ones on the open half-line. -/
theorem top_eq (hg : FundamentalSolution n g) {y : ℝ} (hy : 0 < y) :
    g n y = -(∑ j ∈ Finset.range n, coeff n j * g j y) := by
  have he := hg.ode y hy
  rw [Finset.sum_range_succ, coeff_self hg.pos, one_mul] at he
  linarith only [he]

private structure RegularMode (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  integrable : IntegrableOn f (Ioi 0)
  moment : IntegrableOn (fun y => y * f y) (Ioi 0)
  decay : Tendsto f atTop (𝓝 0)

private theorem RegularMode.scale {f : ℝ → ℝ} (hf : RegularMode f) (c : ℝ) :
    RegularMode (fun y => c * f y) := by
  refine ⟨continuous_const.mul hf.cont, hf.integrable.const_mul c, ?_, ?_⟩
  · simpa only [mul_left_comm c] using! hf.moment.const_mul c
  · simpa only [mul_zero] using hf.decay.const_mul c

private theorem RegularMode.sum {f : ℕ → ℝ → ℝ}
    (hf : ∀ j < n, RegularMode (f j)) :
    RegularMode (fun y => ∑ j ∈ Finset.range n, f j y) := by
  refine ⟨continuous_finsetSum _ (fun j hj => (hf j (Finset.mem_range.mp hj)).cont),
    integrable_finsetSum _ (fun j hj => (hf j (Finset.mem_range.mp hj)).integrable),
    ?_, ?_⟩
  · simp_rw [Finset.mul_sum]
    exact integrable_finsetSum (f := fun j y => y * f j y) _
      (fun j hj => (hf j (Finset.mem_range.mp hj)).moment)
  · simpa using tendsto_finsetSum (f := f) (a := fun _ => 0) (Finset.range n)
      (fun j hj => (hf j (Finset.mem_range.mp hj)).decay)

/-- Finite linear combinations of the modes in the differential equation. -/
private inductive ModeSpan (n : ℕ) (g : ℕ → ℝ → ℝ) : (ℝ → ℝ) → Prop
  | basic (j : ℕ) (hj : j ≤ n) : ModeSpan n g (g j)
  | scale {f : ℝ → ℝ} (c : ℝ) (hf : ModeSpan n g f) : ModeSpan n g (fun y => c * f y)
  | sum {f : ℕ → ℝ → ℝ} (hf : ∀ j < n, ModeSpan n g (f j)) :
      ModeSpan n g (fun y => ∑ j ∈ Finset.range n, f j y)

private theorem ModeSpan.regular (hg : FundamentalSolution n g)
    (hm : ∀ j < n, IntegrableOn (fun y => y * g j y) (Ioi 0))
    {f : ℝ → ℝ} (hf : ModeSpan n g f) : RegularMode f := by
  have hl (j : ℕ) (hj : j < n) : RegularMode (g j) :=
    ⟨hg.cont _ hj.le, hg.integrable _ hj.le, hm _ hj, hg.decay _ hj⟩
  induction hf with
  | scale c _ ih => exact ih.scale c
  | sum _ ih => exact RegularMode.sum ih
  | basic j hj =>
    rcases hj.eq_or_lt with rfl | hj
    · have hs := (RegularMode.sum (f := fun i y => coeff j i * g i y)
        (n := j) (fun i hi => (hl i hi).scale (coeff j i))).scale (-1)
      refine ⟨hg.cont _ le_rfl, hg.integrable _ le_rfl, ?_, ?_⟩
      · apply hs.moment.congr
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [hg.top_eq hy, neg_one_mul]
      · apply hs.decay.congr'
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        rw [hg.top_eq hy, neg_one_mul]
    · exact hl j hj

private theorem ModeSpan.derivative (hg : FundamentalSolution n g)
    {f : ℝ → ℝ} (hf : ModeSpan n g f) :
    ∃ d, ModeSpan n g d ∧ ∀ y ∈ Ioi (0 : ℝ), HasDerivAt f (d y) y := by
  induction hf with
  | scale c _ ih =>
    obtain ⟨d, hd, he⟩ := ih
    exact ⟨_, .scale c hd, fun y hy => (he y hy).const_mul c⟩
  | @sum f _ ih =>
    choose! d hd he using ih
    refine ⟨_, .sum hd, fun y hy => ?_⟩
    exact HasDerivAt.fun_sum (A := f) (A' := fun i => d i y)
      fun i hi => he i (Finset.mem_range.mp hi) y hy
  | basic j hj =>
    rcases hj.eq_or_lt with hj | hj
    · subst j
      refine ⟨_, .scale (-1) (.sum (f := fun i y => coeff n i * g (i+1) y)
        (fun i hi => .scale _ (.basic _ hi))), fun y hy => ?_⟩
      have hd := HasDerivAt.fun_sum (u := Finset.range n)
        (A := fun i x => coeff n i * g i x) (A' := fun i => coeff n i * g (i+1) y)
        (fun i hi => (hg.step i (Finset.mem_range.mp hi) y hy).const_mul (coeff n i))
      apply (hd.const_mul (-1)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hy] with x hx
      rw [hg.top_eq hx, neg_one_mul]
    · exact ⟨g (j+1), .basic _ hj, hg.step j hj⟩

/-- All the signed high modes exist. The only extra hypothesis on the
fundamental solution is first-moment integrability below order `n`. -/
theorem exists_signedModes (hg : FundamentalSolution n g)
    (hm : ∀ j < n, IntegrableOn (fun y => y * g j y) (Ioi 0)) :
    ∃ h, h 0 = -g n ∧ SignedModes n h := by
  let V := {f : ℝ → ℝ // ModeSpan n g f}
  have step (f : V) : ∃ d : V, ∀ y ∈ Ioi (0 : ℝ), HasDerivAt f.val (-d.val y) y := by
    obtain ⟨d, hd, he⟩ := f.property.derivative hg
    refine ⟨⟨_, .scale (-1) hd⟩, fun y hy => ?_⟩
    simpa using he y hy
  choose D hD using step
  have h0 : ModeSpan n g (-g n) := by
    simpa [Pi.neg_def] using ModeSpan.scale (-1) (ModeSpan.basic (g := g) n le_rfl)
  let v : ℕ → V := Nat.rec ⟨-g n, h0⟩ (fun _ f => D f)
  let h := fun i => (v i).val
  have hr (i : ℕ) : RegularMode (h i) := (v i).property.regular hg hm
  exact ⟨h, rfl, hg.signedModes rfl (fun i _ => (hr i).cont)
    (fun i _ => (hr i).integrable) (fun i _ => (hr i).moment)
    (fun i _ => (hr i).decay) (fun i _ => hD (v i))⟩

/-- A single family of genuine signed derivatives realizes the first-test
bound of §5 at each interior order. The scale may depend on the order. -/
theorem first_test (hg : FundamentalSolution n g)
    (hm : ∀ j < n, IntegrableOn (fun y => y * g j y) (Ioi 0)) :
    ∃ h, h 0 = -g n ∧ SignedModes n h ∧ ∀ i : ℕ, i+2 < n →
      let R := coeff n i / coeff n (i+1)
      let S := coeff n (i+1) / coeff n (i+2)
      ∃ z ∈ Ioo (1 / (2*R)) (2/R),
        1.44 * (1 / (1 + S / (2*R)) - 1/3) ≤
          2 * |∫ y in Ioi (0 : ℝ), z*y*Real.exp (-z*y) * h (i+1) y| / coeff n (i+1) := by
  obtain ⟨h, h0, hs⟩ := hg.exists_signedModes hm
  exact ⟨h, h0, hs, fun _ hi => hs.first_test hi⟩

#print axioms exists_signedModes
#print axioms first_test

end KiwiLean.R411.FundamentalSolution
