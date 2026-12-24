module

public import KiwiLean.P5a.SpreadResidue
public import KiwiLean.P5a.SpreadConditional

/-! # A fine-bin tail bound for one marked residue class -/

@[expose] public section
namespace KiwiLean.P5a.Spread
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ProbabilityTheory

set_option maxHeartbeats 1000000

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {a : ℤ → ℝ} {K n H M : ℕ} {A : Set (ℕ → ℝ)}

open FineBins

def trialPast (h : IID X μ) (r K : ℕ) : Filtration ℕ m where
  seq i := walkPast h.meas (base r K i)
  mono' _ _ hle := (walkPast h.meas).mono (base_mono r K hle)
  le' _ := (walkPast h.meas).le _

theorem measurable_label (h : IID X μ) (hA : Mark K A) (z : ℤ) (H M r : ℕ)
    {i j : ℕ} (hj : j < i) :
    Measurable[trialPast h r K i] (fun ω => label z H M K r A (sample X ω) j) := by
  classical
  have hh : base r K j + K ≤ base r K i := by
    rw [← base_succ]
    exact base_mono r K hj
  have he : Measurable[walkPast h.meas (base r K j + K)]
      (fun ω => label z H M K r A (sample X ω) j) :=
    Measurable.ite (hA.revealed h (base r K j))
      ((measurable_bin z H M).comp (measurable_position h.meas _)) measurable_const
  exact he.mono ((walkPast h.meas).mono hh) le_rfl

def Budget (F : ℝ → ℝ) (a : ℤ → ℝ) (n H M : ℕ) (x : ℕ → ℝ) : Prop :=
  (∑' j, a j) * maxOccupation F (walk x) n H / M ≤
    128 * ((H * M : ℕ) : ℝ) / (2 * (exp 1 - 1))

private theorem word_tail (he : Spread.Envelope X μ K A M a) (hA : Mark K A)
    (h : ClockLaw X μ) (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    (z : ℤ) (r : ℕ) (hK : 0 < K) (hH : 0 < H) (hM : 0 < M)
    {l : List ℕ} (hl : l ∈ words (H*M)) (n : ℕ) :
    μ.real {ω | count (label z H M K r A (sample X ω)) l (trials r K n) = 128 * (H*M) ∧
      Budget (clock μ (X 0)) a n H M (sample X ω)} ≤ exp (-(128 * ((H*M : ℕ) : ℝ)) / 2) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨_, hord, hlt⟩ := mem_words.mp hl
  let ℱ := trialPast h.toIID r K
  let Y (ω) := label z H M K r A (sample X ω)
  let Z (t : ℕ) (ω : Ω) : ℝ :=
    if count (Y ω) l t < l.length ∧ FineBins.target (Y ω) l t = Y ω t then 1 else 0
  let s (ω : Ω) := schedule z M (Y ω) l
  let P (t : ℕ) (ω : Ω) := a ⌊walk (sample X ω) (base r K t) - (s ω t : ℝ)⌋ / M
  have ht (t : ℕ) : Measurable[ℱ t] (fun ω => FineBins.target (Y ω) l t) :=
    @measurable_target t Ω (ℱ t) Y (fun _ hr => measurable_label h.toIID hA z H M r hr) l
  have had (t : ℕ) : Measurable[ℱ (t+1)] (Z t) := by
    have hcnt : Measurable[ℱ t] (fun ω => count (Y ω) l t) :=
      @measurable_count t Ω (ℱ t) Y (fun _ hr => measurable_label h.toIID hA z H M r hr) l
    have hsub := ℱ.mono (Nat.le_succ t)
    exact Measurable.ite ((measurableSet_lt (hcnt.mono hsub le_rfl) measurable_const).inter
      (measurableSet_eq_fun ((ht t).mono hsub le_rfl)
        (measurable_label h.toIID hA z H M r (Nat.lt_succ_self t)))) measurable_const measurable_const
  have hz (t : ℕ) (ω : Ω) : Z t ω = 0 ∨ Z t ω = 1 := by
    unfold Z
    split <;> simp
  have hp (t : ℕ) : μ[Z t | ℱ t] ≤ᵐ[μ] P t := by
    have had' : Measurable[walkPast h.meas (base r K t + K)] (Z t) := by
      rw [← base_succ]
      exact had t
    refine he.conditional hA h ha hM (t := base r K t) (z := fun ω => s ω t)
      (y := fun ω => (z : ℝ) + (FineBins.target (Y ω) l t : ℝ) / M) ?_ ?_ had' (hz t) ?_
    · exact (measurable_of_countable (fun b : ℕ => z + ((b / M : ℕ) : ℤ))).comp (ht t)
    · exact (measurable_of_countable (fun b : ℕ => (z : ℝ) + (b : ℝ) / M)).comp (ht t)
    · intro ω hω
      have heq : FineBins.target (Y ω) l t = Y ω t := by
        simp only [Z, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at hω
        exact hω.2
      have hlt' := target_lt (Y ω) (Nat.mul_pos hH hM) hlt t
      have hm : shift (base r K t) (sample X ω) ∈ A := by
        by_contra hb
        have hy : Y ω t = H*M := by simp only [Y,label,ite_eq_right hb]
        exact hlt'.ne (heq.trans hy)
      refine ⟨hm,?_⟩
      have hy : Y ω t = bin z H M (walk (sample X ω) (base r K t + K)) := by
        simp only [Y,label,ite_eq_left hm]
      exact bin_bounds (z := z) (y := walk (sample X ω) (base r K t + K)) hM hlt'
        (hy.symm.trans heq.symm)
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) (hit_tail (μ := μ) (ℱ := ℱ)
    (n := trials r K n) (Z := Z) (P := P) (fun t _ => had t) (fun t _ => hz t)
    (fun t _ => hp t) (128 * ((H * M : ℕ) : ℝ)))
  rintro ω ⟨hcnt, hsmall⟩
  constructor
  · have hEq := count_real_eq_sum (Y ω) l (trials r K n)
    change count (Y ω) l _ = _ at hcnt
    rw [hcnt, Nat.cast_mul, Nat.cast_ofNat] at hEq
    exact hEq.le
  · have hsched : IsSchedule z H (s ω) := isSchedule z (Y ω) hH hM hord hlt
    have hi := h.square.integrable (by norm_num)
    exact (residue_budget (r := r) (n := n) (S := walk (sample X ω))
      (clock_nonneg hi h.centered) (clock_le hi) h.near ha hs hK hM hsched).trans hsmall

def Exceptional (X : ℕ → Ω → ℝ) (μ : Measure Ω) (z : ℤ) (H M n K r : ℕ)
    (A : Set (ℕ → ℝ)) (a : ℤ → ℝ) : Set Ω :=
  {ω | (∃ s : Finset ℕ, MonotoneOn (walk (sample X ω)) (s : Set ℕ) ∧
      128*(H*M) ≤ (selected K r n A (sample X ω) s).card) ∧
    (∀ t ≤ n, (z:ℝ) ≤ walk (sample X ω) t ∧ walk (sample X ω) t < (z:ℝ)+H) ∧
      Budget (clock μ (X 0)) a n H M (sample X ω)}

theorem trial_tail (he : Spread.Envelope X μ K A M a) (hA : Mark K A)
    (h : ClockLaw X μ) (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    (z : ℤ) (r : ℕ) (hK : 0 < K) (hH : 0 < H) (hM : 0 < M) (n : ℕ) :
    μ.real (Exceptional X μ z H M n K r A a) ≤ exp (-(128 * ((H*M : ℕ) : ℝ)) / 4) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let E (w : List ℕ) := {ω | count (label z H M K r A (sample X ω)) w (trials r K n) = 128*(H*M) ∧
    Budget (clock μ (X 0)) a n H M (sample X ω)}
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) (words_union (μ := μ) (H * M) E
    fun _ hw => word_tail he hA h ha hs z r hK hH hM hw n)
  rintro ω ⟨⟨s,hm,hc⟩,hr,hb⟩
  obtain ⟨w,hw,heq⟩ := selected_word hK hM hr hm hc
  exact Set.mem_iUnion₂.mpr ⟨w, hw, heq, hb⟩

end KiwiLean.P5a.Spread
