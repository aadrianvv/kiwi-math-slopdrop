import KiwiLean.R191.Macbeath
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# R191 §3: the common-cap tuple integral

We separate one coordinate and retain the other q-1. The inverse Jacobian
is q^d. For the fibre estimate we dilate the symmetric region by q, not
q-1: this costs only a dimension-dependent constant when q ≤ d and gives a
uniform proof including q=1. The reflected point is then the mean obtained
by replacing a tuple entry by its barycenter.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The barycenter of a nonempty ordered tuple. -/
noncomputable def tupleMean (b : Fin (n+1) → E) : E :=
  ((n+1 : ℕ) : ℝ)⁻¹ • ∑ i, b i

theorem tupleMean_mem {C : Set E} (hC : Convex ℝ C)
    {b : Fin (n+1) → E} (hb : ∀ i, b i ∈ C) : tupleMean b ∈ C := by
  have hc := hC.centerMass_mem (t := Finset.univ) (z := b) (w := fun _ => 1)
    (fun _ _ => zero_le_one) (by simp; positivity) (fun i _ => hb i)
  simpa [Finset.centerMass, tupleMean] using hc

/-- Move a point towards z by the inverse of the tuple length. -/
noncomputable def contracted (n : ℕ) (z b : E) : E :=
  z + ((n+1 : ℕ) : ℝ)⁻¹ • (b - z)

/-- The reflection of a contracted entry replaces that entry by z in the
barycenter. Thus no subtraction or division by q-1 is needed. -/
theorem reflect_contracted (b : Fin (n+1) → E) (i : Fin (n+1)) :
    tupleMean b + tupleMean b - contracted n (tupleMean b) (b i) =
      tupleMean (Function.update b i (tupleMean b)) := by
  have hs : ∑ j, Function.update b i (tupleMean b) j =
      (∑ j, b j) + (tupleMean b - b i) := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
      ← Finset.sum_erase_add _ b (Finset.mem_univ i)]
    abel
  change _ = ((n+1 : ℕ) : ℝ)⁻¹ • ∑ j, Function.update b i (tupleMean b) j
  rw [hs, smul_add]
  unfold contracted tupleMean
  simp only [smul_sub]
  abel

theorem contracted_mem_macbeath {K : Set E} (hK : Convex ℝ K)
    {b : Fin (n+1) → E} (hb : ∀ i, b i ∈ K) (i : Fin (n+1)) :
    contracted n (tupleMean b) (b i) ∈ macbeath K (tupleMean b) := by
  have hz := tupleMean_mem hK hb
  refine ⟨hK.add_smul_mem hz (by rw [add_sub_cancel]; exact hb i) ?_, ?_⟩
  · exact ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩
  · rw [reflect_contracted]
    apply tupleMean_mem hK
    intro j
    by_cases h : j = i
    · simpa [h] using hz
    · simpa [Function.update_of_ne h] using hb j

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Pulling a set back by an inverse contraction has the same factor everywhere,
including in dimension zero. -/
theorem measure_inverse_smul (n : ℕ) (S : Set E) :
    μ ((fun b => ((n+1 : ℕ) : ℝ)⁻¹ • b) ⁻¹' S) =
      ((n+1 : ℕ) : ℝ≥0∞) ^ Module.finrank ℝ E * μ S := by
  rw [Measure.addHaar_preimage_smul μ (by positivity), inv_pow, inv_inv,
    abs_of_nonneg (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]

theorem measure_contracted_preimage (n : ℕ) (z : E) (S : Set E) :
    μ (contracted n z ⁻¹' S) = ((n+1 : ℕ) : ℝ≥0∞) ^ Module.finrank ℝ E * μ S := by
  change μ ((fun b => b - z) ⁻¹' ((fun b => ((n+1 : ℕ) : ℝ)⁻¹ • b) ⁻¹'
    ((fun w => z + w) ⁻¹' S))) = _
  simp only [sub_eq_add_neg]
  rw [measure_preimage_add_right, measure_inverse_smul, measure_preimage_add]

/-- The actual change of variables, retaining the tail. -/
noncomputable def meanAndTail (b : Fin (n+1) → E) : E × (Fin n → E) :=
  (tupleMean b, fun i => b i.succ)

theorem measure_meanAndTail_preimage {S : Set (E × (Fin n → E))} (hS : MeasurableSet S) :
    Measure.pi (fun _ : Fin (n+1) => μ) (meanAndTail ⁻¹' S) =
      ((n+1 : ℕ) : ℝ≥0∞) ^ Module.finrank ℝ E *
        μ.prod (Measure.pi (fun _ : Fin n => μ)) S := by
  let T : E × (Fin n → E) → E × (Fin n → E) :=
    fun p => (((n+1 : ℕ) : ℝ)⁻¹ • (p.1 + ∑ i, p.2 i), p.2)
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) 0
  have hm : meanAndTail = T ∘ split := by
    funext b
    change (tupleMean b, fun i => b i.succ) =
      (((n+1 : ℕ) : ℝ)⁻¹ • (b 0 + ∑ i : Fin n, b (Fin.succAbove 0 i)),
        fun i => b (Fin.succAbove 0 i))
    simp [tupleMean, Fin.sum_univ_succ]
  have hT : MeasurableSet (T ⁻¹' S) := by
    apply hS.preimage
    exact (show Continuous T by unfold T; fun_prop).measurable
  have hp : MeasurePreserving split (Measure.pi (fun _ => μ))
      (μ.prod (Measure.pi (fun _ => μ))) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  rw [hm, Set.preimage_comp, hp.measure_preimage hT.nullMeasurableSet,
    Measure.prod_apply_symm hT, Measure.prod_apply_symm hS,
    ← lintegral_const_mul _ (measurable_measure_prodMk_right hS)]
  refine lintegral_congr fun b => ?_
  change μ ((fun x => x + ∑ i, b i) ⁻¹' ((fun x => ((n+1 : ℕ) : ℝ)⁻¹ • x) ⁻¹'
    ((fun x => (x,b)) ⁻¹' S))) = _
  rw [measure_preimage_add_right, measure_inverse_smul]

/-- Points jointly covered with x. The measure of this section is Vₜ(x). -/
def capPartners (K : Set E) (t : ℝ≥0∞) (x : E) : Set E :=
  {z | ∃ C ∈ smallCaps μ K t, x ∈ C ∧ z ∈ C}

/-- Ordered tuples covered by one cap, not merely pairwise shareable caps. -/
def capTuples (K : Set E) (t : ℝ≥0∞) (q : ℕ) (x : E) : Set (Fin q → E) :=
  {b | ∃ C ∈ smallCaps μ K t, x ∈ C ∧ ∀ i, b i ∈ C}

/-- Cover the allowed points in mean-and-tail coordinates. The extra volume
cutoff on the mean keeps the fibre estimate valid even at points added by
the measurable hull. This way (7) needs no measurability assumptions on
existential projections. -/
private def tupleCover (K : Set E) (t : ℝ≥0∞) (x : E) (n : ℕ) : Set (E × (Fin n → E)) :=
  {p | p.1 ∈ toMeasurable μ (capPartners μ K t x) ∧ μ (macbeath K p.1) ≤ 2 * t ∧
    ∀ i, contracted n p.1 (p.2 i) ∈ macbeath K p.1}

private theorem measurableSet_tupleCover {K : Set E} (hK : IsClosed K)
    (t : ℝ≥0∞) (x : E) (n : ℕ) : MeasurableSet (tupleCover μ K t x n) := by
  have mg := (isClosed_macbeath_graph hK).measurableSet
  have mv : Measurable fun z => μ (macbeath K z) := measurable_measure_prodMk_left mg
  refine ((measurableSet_toMeasurable μ _).preimage measurable_fst).inter
    ((measurableSet_le (mv.comp measurable_fst) measurable_const).inter ?_)
  change MeasurableSet {p : E × (Fin n → E) | ∀ i, contracted n p.1 (p.2 i) ∈ macbeath K p.1}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact mg.preimage (show Continuous (fun p : E × (Fin n → E) =>
    (p.1, contracted n p.1 (p.2 i))) by unfold contracted; fun_prop).measurable

private theorem capTuples_subset {K : Set E} (hc : Convex ℝ K)
    (t : ℝ≥0∞) (x : E) (n : ℕ) :
    capTuples μ K t (n+1) x ⊆ meanAndTail ⁻¹' tupleCover μ K t x n := by
  rintro b ⟨C, hC, hx, hb⟩
  have hz := tupleMean_mem (convex_smallCaps hc hC) hb
  exact ⟨subset_toMeasurable μ _ ⟨C, hC, hx, hz⟩, measure_macbeath_le_of_smallCaps hC hz,
    fun i => contracted_mem_macbeath hc (fun j => smallCaps_subset hC (hb j)) i.succ⟩

private theorem measure_tupleCover_le {K : Set E} (hK : IsClosed K)
    (t : ℝ≥0∞) (x : E) (n : ℕ) :
    μ.prod (Measure.pi (fun _ : Fin n => μ)) (tupleCover μ K t x n) ≤
      (((n+1 : ℕ) : ℝ≥0∞) ^ Module.finrank ℝ E * (2*t)) ^ n * μ (capPartners μ K t x) := by
  let R := toMeasurable μ (capPartners μ K t x)
  have hR : MeasurableSet R := measurableSet_toMeasurable _ _
  rw [Measure.prod_apply (measurableSet_tupleCover μ hK t x n),
      ← measure_toMeasurable (μ := μ) (capPartners μ K t x),
      ← lintegral_indicator_const hR]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ R ∧ μ (macbeath K z) ≤ 2*t
  · rw [indicator_of_mem hz.1]
    have sub : Prod.mk z ⁻¹' tupleCover μ K t x n ⊆
        univ.pi (fun _ : Fin n => contracted n z ⁻¹' macbeath K z) :=
      fun _ h i _ => h.2.2 i
    apply (measure_mono sub).trans
    rw [Measure.pi_pi]
    simp only [measure_contracted_preimage, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left' (mul_le_mul_right hz.2 _) _
  · have e : Prod.mk z ⁻¹' tupleCover μ K t x n = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => hz ⟨h.1, h.2.1⟩
    rw [e, measure_empty]
    exact zero_le

/-- Exact q-dependent bound, with ambient product measure. This has no
restriction on q except nonemptiness and allows degenerate closed convex K. -/
theorem measure_capTuples_le {K : Set E} (hK : IsClosed K) (hc : Convex ℝ K)
    (t : ℝ≥0∞) (x : E) (n : ℕ) :
    Measure.pi (fun _ : Fin (n+1) => μ) (capTuples μ K t (n+1) x) ≤
      ((n+1 : ℕ) : ℝ≥0∞) ^ Module.finrank ℝ E *
        ((((n+1 : ℕ) : ℝ≥0∞) ^ Module.finrank ℝ E * (2*t)) ^ n * μ (capPartners μ K t x)) := by
  apply (measure_mono (capTuples_subset μ hc t x n)).trans
  rw [measure_meanAndTail_preimage μ (measurableSet_tupleCover μ hK t x n)]
  exact mul_le_mul_right (measure_tupleCover_le μ hK t x n) _

/-- A single constant valid simultaneously for all q in the range [1,d]. -/
def tupleConstant (d : ℕ) : ℕ := d ^ d * (d ^ d * 2) ^ d

/-- R191 (7), in nonnegative extended reals, for independent points with
law μ restricted to K. No normalization is required. -/
theorem measure_restrict_capTuples_le {K : Set E} (hK : IsClosed K) (hc : Convex ℝ K)
    (t : ℝ≥0∞) {q : ℕ} (hq : 1 ≤ q) (hqd : q ≤ Module.finrank ℝ E) (x : E) :
    Measure.pi (fun _ : Fin q => μ.restrict K) (capTuples μ K t q x) ≤
      tupleConstant (Module.finrank ℝ E) * t ^ (q-1) * μ (capPartners μ K t x) := by
  obtain _ | n := q
  · omega
  let d := Module.finrank ℝ E
  have hq' : ((n+1 : ℕ) : ℝ≥0∞) ≤ d := Nat.cast_le.mpr hqd
  have hd : 1 ≤ (d : ℝ≥0∞) := by exact_mod_cast hq.trans hqd
  have hpow := pow_le_pow_left' hq' d
  have hb : (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞)^d * 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) (by norm_num)
  rw [← Measure.restrict_pi_pi (fun _ : Fin (n+1) => μ) (fun _ => K)]
  apply (Measure.restrict_le_self _).trans
  apply (measure_capTuples_le μ hK hc t x n).trans
  change ((n+1 : ℕ) : ℝ≥0∞)^d * ((((n+1 : ℕ) : ℝ≥0∞)^d * (2*t))^n *
    μ (capPartners μ K t x)) ≤ (tupleConstant d : ℝ≥0∞) * t^n * μ (capPartners μ K t x)
  rw [← mul_assoc, ← mul_assoc _ 2 t, mul_pow, ← mul_assoc]
  apply mul_le_mul_left
  apply mul_le_mul_left
  simp only [tupleConstant, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul' hpow ((pow_le_pow_left' (mul_le_mul_left hpow 2) n).trans
    (pow_le_pow_right₀ hb (Nat.le_of_succ_le hqd)))

/-- R191 (7) as a real-valued probability estimate when μ K = 1. -/
theorem real_capTuples_le {K : Set E} (hK : IsClosed K) (hc : Convex ℝ K)
    (hvol : μ K ≠ ∞) {t : ℝ} (ht : 0 ≤ t) {q : ℕ} (hq : 1 ≤ q)
    (hqd : q ≤ Module.finrank ℝ E) (x : E) :
    (Measure.pi (fun _ : Fin q => μ.restrict K)).real (capTuples μ K (ENNReal.ofReal t) q x) ≤
      (tupleConstant (Module.finrank ℝ E) : ℝ) * t ^ (q-1) *
        μ.real (capPartners μ K (ENNReal.ofReal t) x) := by
  have hs : capPartners μ K (ENNReal.ofReal t) x ⊆ K := by
    rintro z ⟨C, hC, _, hz⟩
    exact smallCaps_subset hC hz
  have hfin := (measure_mono hs).trans_lt (lt_top_iff_ne_top.mpr hvol)
  have h := ENNReal.toReal_mono (by finiteness)
    (measure_restrict_capTuples_le μ hK hc (ENNReal.ofReal t) hq hqd x)
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht,
    ENNReal.toReal_natCast] using h

end KiwiLean.R191
