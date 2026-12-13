module

public import KiwiLean.P5a.Blocks
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal inequalities for iid centered walks

The walk starts at zero. A one-step estimate with a predictable linear
term gives both Kolmogorov's tail bound and the second moment estimate
for the maximum. The proof only uses independence from the past and the
common first two moments.
-/

@[expose] public section
namespace KiwiLean.P5a

open MeasureTheory ProbabilityTheory Finset Real

/-- Largest absolute displacement through time `n`, including both endpoints. -/
noncomputable def maxPosition : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, x => max (maxPosition n x) |walk x (n + 1)|

variable {n t : ℕ} {x y : ℕ → ℝ}

theorem abs_walk_le_maxPosition (x : ℕ → ℝ) (ht : t ≤ n) :
    |walk x t| ≤ maxPosition n x := by
  induction n with
  | zero => simp [Nat.eq_zero_of_le_zero ht, walk, maxPosition]
  | succ n ih =>
    rw [maxPosition]
    rcases ht.eq_or_lt with h | h
    · rw [h]
      exact le_max_right _ _
    · exact (ih (Nat.le_of_lt_succ h)).trans (le_max_left _ _)

theorem maxPosition_nonneg (n : ℕ) (x : ℕ → ℝ) : 0 ≤ maxPosition n x :=
  (abs_nonneg _).trans (abs_walk_le_maxPosition x (le_refl n))

theorem maxPosition_le_iff {R : ℝ} :
    maxPosition n x ≤ R ↔ ∀ t ≤ n, |walk x t| ≤ R := by
  refine ⟨fun h _ ht => (abs_walk_le_maxPosition x ht).trans h, ?_⟩
  induction n with
  | zero => intro h; simpa [maxPosition, walk] using h 0 le_rfl
  | succ n ih =>
    intro h
    rw [maxPosition]
    exact max_le (ih fun t ht => h t (Nat.le_succ_of_le ht)) (h _ le_rfl)

theorem maxPosition_congr (h : ∀ i < n, x i = y i) :
    maxPosition n x = maxPosition n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : walk x (n + 1) = walk y (n + 1) :=
      sum_congr rfl fun i hi => h i (mem_range.mp hi)
    rw [maxPosition, maxPosition, ih (fun i hi => h i (by omega)), he]

theorem measurable_maxPosition (n : ℕ) : Measurable (maxPosition n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.max (continuous_abs.measurable.comp (measurable_walk (n + 1)))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem IID.indepFun_prefix (h : IID X μ) {F : (ℕ → ℝ) → ℝ}
    (hf : Measurable F) (hpre : ∀ x y : ℕ → ℝ, (∀ i < n, x i = y i) → F x = F y) :
    IndepFun (fun ω => F (sample X ω)) (X n) μ := by
  let S := Set.Iio n
  let T := Set.Ici n
  let f (x : S → ℝ) (i : ℕ) : ℝ := if hi : i < n then x ⟨i, hi⟩ else 0
  have hfm : Measurable f := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i < n
    · simpa [f, hi] using measurable_pi_apply (X := fun _ : S => ℝ) (⟨i, hi⟩ : S)
    · simp [f, hi]
  have hi := h.indep.indepFun_set S T (Set.Iio_disjoint_Ici le_rfl) h.meas
  have he : (fun ω => F (sample X ω)) =
      (F ∘ f) ∘ (fun ω (i : S) => X i ω) := by
    funext ω
    exact hpre _ _ (by intro i hi; simp [f, hi, sample])
  rw [he]
  exact hi.comp (hf.comp hfm)
    (measurable_pi_apply (X := fun _ : T => ℝ) (⟨n, Set.mem_Ici.mpr le_rfl⟩ : T))

theorem IID.memLp_maxPosition (h : IID X μ) (hX : MemLp (X 0) 2 μ) (n : ℕ) :
    MemLp (fun ω => maxPosition n (sample X ω)) 2 μ := by
  induction n with
  | zero => exact MemLp.zero
  | succ n ih =>
    have hw : MemLp (fun ω => walk (sample X ω) (n + 1)) 2 μ :=
      memLp_finsetSum (range (n + 1)) (f := X) fun i _ => (h.law 0 i).memLp_snd hX
    exact ih.sup hw.abs

variable [IsProbabilityMeasure μ]

theorem IID.integrable_maxPosition (h : IID X μ) (hX : MemLp (X 0) 2 μ) (n : ℕ) :
    Integrable (fun ω => maxPosition n (sample X ω)) μ :=
  (h.memLp_maxPosition hX n).integrable (by norm_num)

/-- A pathwise quadratic upper bound, with an arbitrary predictable
linear term. The linear term integrates to zero. -/
private theorem IID.maximum_potential (h : IID X μ) (hX : MemLp (X 0) 2 μ)
    (h₀ : ∫ ω, X 0 ω ∂μ = 0) (P G : ℝ → ℝ → ℝ) (b C : ℝ)
    (hg : Measurable (Function.uncurry G))
    (hb : ∀ m s : ℝ, |s| ≤ m → |G m s| ≤ b * m)
    (hp : P 0 0 = 0)
    (hstep : ∀ m s y : ℝ, |s| ≤ m →
      P (max m |s + y|) (s + y) ≤ P m s + (G m s * y + C * y ^ 2))
    (n : ℕ) (F : Ω → ℝ) (hnn : ∀ ω, 0 ≤ F ω)
    (hf : ∀ ω, F ω ≤ P (maxPosition n (sample X ω)) (walk (sample X ω) n)) :
    (∫ ω, F ω ∂μ) ≤ n * (C * ∫ ω, X 0 ω ^ 2 ∂μ) := by
  let g (i : ℕ) (x : ℕ → ℝ) := G (maxPosition i x) (walk x i)
  let Y (i : ℕ) (ω : Ω) := g i (sample X ω) * X i ω + C * X i ω ^ 2
  have hY (i : ℕ) : Integrable (Y i) μ ∧
      (∫ ω, Y i ω ∂μ) = C * ∫ ω, X 0 ω ^ 2 ∂μ := by
    have hmg : Measurable (g i) := hg.comp
      ((measurable_maxPosition i).prodMk (measurable_walk i))
    have hi : IndepFun (fun ω => g i (sample X ω)) (X i) μ := by
      refine h.indepFun_prefix hmg ?_
      intro x y he
      have hw : walk x i = walk y i := sum_congr rfl fun j hj => he j (mem_range.mp hj)
      unfold g
      rw [maxPosition_congr he, hw]
    have hgi : Integrable (fun ω => g i (sample X ω)) μ := by
      apply ((h.integrable_maxPosition hX i).const_mul b).mono'
        (hmg.comp h.sample_meas).aestronglyMeasurable
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs]
      exact hb _ _ (abs_walk_le_maxPosition _ le_rfl)
    have hXi := (h.law 0 i).memLp_snd hX
    have hXi' := hXi.integrable (by norm_num)
    have hprod : Integrable (fun ω => g i (sample X ω) * X i ω) μ :=
      hi.integrable_mul hgi hXi'
    refine ⟨hprod.add (hXi.integrable_sq.const_mul _), ?_⟩
    unfold Y
    rw [integral_add hprod (hXi.integrable_sq.const_mul _),
      hi.integral_fun_mul_eq_mul_integral hgi.1 hXi'.1,
      (h.law i 0).integral_eq, h₀, mul_zero, zero_add, integral_const_mul,
      (h.law i 0).sq.integral_eq]
  have hpath (ω : Ω) (t : ℕ) :
      P (maxPosition t (sample X ω)) (walk (sample X ω) t) ≤ ∑ i ∈ range t, Y i ω := by
    induction t with
    | zero => simp [maxPosition, walk, hp]
    | succ t ih =>
      rw [sum_range_succ, maxPosition,
        show walk (sample X ω) (t + 1) = walk (sample X ω) t + X t ω from sum_range_succ _ _]
      exact (hstep _ _ _ (abs_walk_le_maxPosition _ le_rfl)).trans (add_le_add_left ih _)
  have hsum := fun i (_ : i ∈ range n) => (hY i).1
  have ht := integral_mono_of_nonneg (ae_of_all μ hnn) (integrable_finsetSum _ hsum)
    (ae_of_all μ fun ω => (hf ω).trans (hpath ω n))
  rw [integral_finsetSum _ hsum] at ht
  simp_rw [fun i => (hY i).2, sum_const, card_range, nsmul_eq_mul] at ht
  exact ht

/-- Kolmogorov's maximal inequality. Once the walk reaches the barrier,
the potential is frozen at its target value `R²`. -/
theorem IID.maxPosition_tail (h : IID X μ) (hX : MemLp (X 0) 2 μ)
    (h₀ : ∫ ω, X 0 ω ∂μ = 0) (n : ℕ) {R : ℝ} (hR : 0 < R) :
    R ^ 2 * μ.real {ω | R ≤ maxPosition n (sample X ω)} ≤
      n * ∫ ω, X 0 ω ^ 2 ∂μ := by
  let A := {ω | R ≤ maxPosition n (sample X ω)}
  let P (m s : ℝ) := if R ≤ m then R ^ 2 else s ^ 2
  let G (m s : ℝ) := if R ≤ m then 0 else 2 * s
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const ((measurable_maxPosition n).comp h.sample_meas)
  have hg : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst)
      measurable_const (measurable_const.mul measurable_snd)
  have hb (m s : ℝ) (hs : |s| ≤ m) : |G m s| ≤ 2 * m := by
    unfold G
    split
    · rw [abs_zero]
      linarith [abs_nonneg s]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  have hstep (m s y : ℝ) (_ : |s| ≤ m) :
      P (max m |s + y|) (s + y) ≤ P m s + (G m s * y + 1 * y ^ 2) := by
    unfold P G
    by_cases hm : R ≤ m
    · rw [ite_eq_left hm, ite_eq_left hm, ite_eq_left (hm.trans (le_max_left _ _))]
      linarith [sq_nonneg y]
    · rw [ite_eq_right hm, ite_eq_right hm]
      split
      next hu =>
        have hu' := (le_max_iff.mp hu).resolve_left hm
        have := sq_le_sq.mpr (show |R| ≤ |s + y| by rwa [abs_of_pos hR])
        linarith
      next => linarith
  have hnn (ω : Ω) : 0 ≤ A.indicator (fun _ => R ^ 2) ω :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hf (ω : Ω) : A.indicator (fun _ => R ^ 2) ω ≤
      P (maxPosition n (sample X ω)) (walk (sample X ω) n) := by
    by_cases hw : ω ∈ A
    · rw [Set.indicator_of_mem hw]
      exact (ite_eq_left hw).symm.le
    · rw [Set.indicator_of_notMem hw]
      unfold P
      split <;> exact sq_nonneg _
  have hmax := h.maximum_potential hX h₀ P G 2 1 hg hb
    (by simp [P, not_le.mpr hR]) hstep n _ hnn hf
  rw [integral_indicator_const _ hA, smul_eq_mul, one_mul, mul_comm] at hmax
  exact hmax

/-- The second moment bound for the running maximum. The potential equals
`m² + (m - 2|s|)²` at maximum `m` and position `s`. Updating the maximum
after the step can only decrease the potential at the new position. -/
theorem IID.maxPosition_sq (h : IID X μ) (hX : MemLp (X 0) 2 μ)
    (h₀ : ∫ ω, X 0 ω ∂μ = 0) (n : ℕ) :
    (∫ ω, maxPosition n (sample X ω) ^ 2 ∂μ) ≤
      4 * n * ∫ ω, X 0 ω ^ 2 ∂μ := by
  let P (m s : ℝ) := 2 * m ^ 2 - 4 * m * |s| + 4 * s ^ 2
  let G (m s : ℝ) := if 0 ≤ s then 8 * s - 4 * m else 8 * s + 4 * m
  have hg : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_le measurable_const measurable_snd)
      ((measurable_const.mul measurable_snd).sub (measurable_const.mul measurable_fst))
      ((measurable_const.mul measurable_snd).add (measurable_const.mul measurable_fst))
  have hb (m s : ℝ) (hs : |s| ≤ m) : |G m s| ≤ 12 * m := by
    unfold G
    rw [abs_le] at hs ⊢
    split <;> constructor <;> linarith
  have hstep (m s y : ℝ) (hs : |s| ≤ m) :
      P (max m |s + y|) (s + y) ≤ P m s + (G m s * y + 4 * y ^ 2) := by
    have hm := (abs_nonneg _).trans hs
    apply le_trans (b := P m (s + y))
    · rcases le_total |s + y| m with hle | hle
      · rw [max_eq_left hle]
      · rw [max_eq_right hle]
        unfold P
        linarith only [sq_nonneg (m - |s + y|)]
    · unfold P G
      split
      next hp =>
        rw [abs_of_nonneg hp]
        linarith only [mul_le_mul_of_nonneg_left (le_abs_self (s + y)) hm]
      next hp =>
        rw [abs_of_nonpos (le_of_not_ge hp)]
        linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (s + y)) hm]
  have hbound (m s : ℝ) : m ^ 2 ≤ P m s := by
    unfold P
    linarith only [sq_nonneg (m - 2 * |s|), sq_abs s]
  have hmax := h.maximum_potential hX h₀ P G 12 4 hg hb (by simp [P]) hstep n
    (fun ω => maxPosition n (sample X ω) ^ 2) (fun _ => sq_nonneg _)
    (fun _ => hbound _ _)
  exact hmax.trans_eq (by ring)

/-- The expected maximum grows at most as twice the root mean square
of the endpoint. -/
theorem IID.mean_maxPosition (h : IID X μ) (hX : MemLp (X 0) 2 μ)
    (h₀ : ∫ ω, X 0 ω ∂μ = 0) (n : ℕ) :
    (∫ ω, maxPosition n (sample X ω) ∂μ) ≤
      (2 * √(∫ ω, X 0 ω ^ 2 ∂μ)) * √n := by
  let M (ω : Ω) := maxPosition n (sample X ω)
  let m := ∫ ω, M ω ∂μ
  have hi : Integrable M μ := h.integrable_maxPosition hX n
  have hi₂ : Integrable (fun ω => M ω ^ 2) μ := (h.memLp_maxPosition hX n).integrable_sq
  have hv : 0 ≤ ∫ ω, (M ω - m) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  simp_rw [sub_sq, mul_comm (2 * M _) m, ← mul_assoc] at hv
  have hs : Integrable (fun ω => M ω ^ 2 - m * 2 * M ω) μ :=
    hi₂.sub (hi.const_mul _)
  rw [integral_add hs (integrable_const _), integral_sub hi₂ (hi.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hv
  have hmean : m ^ 2 ≤ ∫ ω, M ω ^ 2 ∂μ := by
    change 0 ≤ _ - m * 2 * m + m ^ 2 at hv
    linarith only [hv]
  have hvar : 0 ≤ ∫ ω, X 0 ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hle := Real.le_sqrt_of_sq_le (hmean.trans (h.maxPosition_sq hX h₀ n))
  rw [show 4 * (n : ℝ) * (∫ ω, X 0 ω ^ 2 ∂μ) =
    (2 * √(∫ ω, X 0 ω ^ 2 ∂μ) * √n) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hvar, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring, Real.sqrt_sq (by positivity)] at hle
  exact hle

/-- At squared dyadic horizons, one fixed padding suffices to localize
the walk in a centered spatial root with probability at least seven eighths. -/
theorem IID.dyadic_localization (h : IID X μ) (hX : MemLp (X 0) 2 μ)
    (h₀ : ∫ ω, X 0 ω ∂μ = 0) :
    ∃ k : ℕ, ∀ N : ℕ, ∃ A : Set Ω, μ.real A ≤ 1 / 8 ∧
      ∀ ω ∉ A, ∀ t < (2 ^ N) ^ 2, |walk (sample X ω) t| ≤ (2 : ℝ) ^ (N + k) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (8 * ∫ ω, X 0 ω ^ 2 ∂μ)
    (by norm_num : (1 : ℝ) < 4)
  refine ⟨k, fun N => ?_⟩
  let A := {ω | (2 : ℝ) ^ (N + k) ≤ maxPosition ((2 ^ N) ^ 2) (sample X ω)}
  refine ⟨A, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < ((2 : ℝ) ^ (N + k)) ^ 2 by positivity)
    apply (h.maxPosition_tail hX h₀ ((2 ^ N) ^ 2) (by positivity)).trans
    push_cast
    rw [pow_add, mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← pow_mul, Nat.mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith only [hk]
  · exact fun ω hw t ht =>
      (abs_walk_le_maxPosition _ ht.le).trans (le_of_not_ge hw)

/-- The larger polynomial localization used when summing over possible
roots has failure probability at most a constant times `n⁻³`. -/
theorem IID.polynomial_localization (h : IID X μ) (hX : MemLp (X 0) 2 μ)
    (h₀ : ∫ ω, X 0 ω ∂μ = 0) {n : ℕ} (hn : 0 < n) :
    μ.real {ω | (n : ℝ) ^ 2 / 100 ≤ maxPosition n (sample X ω)} ≤
      10000 * (∫ ω, X 0 ω ^ 2 ∂μ) / n ^ 3 := by
  have hR : 0 < (n : ℝ) ^ 2 / 100 := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos hR 2)
  exact (h.maxPosition_tail hX h₀ n hR).trans_eq (by field_simp; ring)

end KiwiLean.P5a
