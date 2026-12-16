import KiwiLean.R191.SymmetricCore
import KiwiLean.R191.HullVolume
import Mathlib.Analysis.Convex.Combination

/-! # A one-sided symmetric-sample hull probability

No general-position hypothesis is needed. A linear dependence among the
centered points supplies signs for which the center is a convex combination.
Averaging over the finite group of reflections gives a uniform lower bound
for sampling from any Macbeath region.
-/
set_option autoImplicit false

open MeasureTheory Set Module
open scoped ENNReal Classical

noncomputable section
namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι]

def hullHit (y : E) (ι : Type*) : Set (ι → E) := {u | y ∈ convexHull ℝ (range u)}

def chooseSign (y : E) (b : Bool) (x : E) : E := if b then x else y+y-x

omit [NormedSpace ℝ E] in
theorem chooseSign_mem_macbeath {y x : E} (b : Bool) {C : Set E} (hx : x ∈ macbeath C y) :
    chooseSign y b x ∈ macbeath C y := by
  cases b
  · exact ⟨hx.2, by simpa [chooseSign] using hx.1⟩
  · exact hx

variable [FiniteDimensional ℝ E]

/-- At least one of the Boolean sign patterns works, also in degenerate configurations. -/
theorem exists_sign_hullHit (hd : finrank ℝ E < Fintype.card ι) (y : E) (u : ι → E) :
    ∃ b : ι → Bool, (fun i => chooseSign y (b i) (u i)) ∈ hullHit y ι := by
  have hn : ¬ LinearIndependent ℝ (fun i => u i - y) :=
    fun h => hd.not_ge h.fintype_card_le_finrank
  obtain ⟨w, hw, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  let b := fun i => decide (0 ≤ w i)
  let v := fun i => chooseSign y (b i) (u i)
  have he (i : ι) : |w i| • (v i - y) = w i • (u i - y) := by
    rcases le_or_gt 0 (w i) with h|h
    · simp [v,chooseSign,b,h,abs_of_nonneg h]
    · simp only [v,chooseSign,b,decide_eq_true_eq,h.not_ge,ite_false,abs_of_neg h]
      module
  have hsum : ∑ i, |w i| • v i = (∑ i, |w i|) • y := by
    rw [← sub_eq_zero, Finset.sum_smul, ← Finset.sum_sub_distrib]
    simpa only [← smul_sub,he] using
      (show ∑ i, |w i| • (v i - y) = 0 by simpa only [he] using hw)
  have hp : 0 < ∑ i, |w i| :=
    Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨j, Finset.mem_univ _, abs_pos.mpr hj⟩
  have hm := Finset.univ.centerMass_mem_convexHull (w := fun i => |w i|) (s := range v)
    (fun _ _ => abs_nonneg _) hp (z := v) (fun i _ => mem_range_self i)
  rw [Finset.centerMass, hsum, inv_smul_smul₀ hp.ne'] at hm
  exact ⟨b,hm⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_hullHit (y : E) (ι : Type*) [Finite ι] : MeasurableSet (hullHit y ι) :=
  ((isClosed_hull_graph ι).preimage
    (show Continuous (fun u : ι → E => (u,y)) from continuous_id.prodMk continuous_const)).measurableSet

variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem measurePreserving_chooseSign (y : E) (b : Bool) :
    MeasurePreserving (chooseSign y b) μ μ := by
  cases b
  · have hm : Measurable (chooseSign y false) := measurable_const.sub measurable_id
    refine ⟨hm, Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply hm hS]
    change μ ((fun w => y + y - w) ⁻¹' S) = _
    simp only [sub_eq_add_neg]
    change μ (Neg.neg ⁻¹' ((fun w => y + y + w) ⁻¹' S)) = _
    rw [Measure.measure_preimage_neg, measure_preimage_add]
  · exact MeasurePreserving.id μ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measureReal_pi_const (μ : Measure E) [SigmaFinite μ] (S : Set E) (ι : Type*)
    [Fintype ι] : (Measure.pi (fun _ : ι => μ)).real (univ.pi fun _ => S) =
      μ.real S ^ Fintype.card ι := by
  simp [Measure.real,Measure.pi_pi]

/-- The probability estimate in unnormalized form for arbitrary finite index sets. -/
theorem macbeath_power_le_hullHit (y : E) {C : Set E} (hC : IsCompact C)
    (hd : finrank ℝ E < Fintype.card ι) :
    μ.real (macbeath C y) ^ Fintype.card ι ≤
      (2 : ℝ) ^ Fintype.card ι * (Measure.pi (fun _ : ι => μ)).real
        (hullHit y ι ∩ univ.pi fun _ => macbeath C y) := by
  let A : Set (ι → E) := univ.pi fun _ => macbeath C y
  let H := hullHit y ι ∩ A
  let ν := Measure.pi (fun _ : ι => μ)
  let T (b : ι → Bool) := fun u : ι → E => fun i => chooseSign y (b i) (u i)
  have hm : MeasurableSet H := (measurableSet_hullHit y ι).inter
    (MeasurableSet.univ_pi fun _ => (isCompact_macbeath hC y).measurableSet)
  have he (b : ι → Bool) : ν (T b ⁻¹' H) = ν H :=
    (measurePreserving_pi (fun _ : ι => μ) (fun _ : ι => μ)
      (f := fun i => chooseSign y (b i)) (fun _ => measurePreserving_chooseSign μ y _)).measure_preimage
        hm.nullMeasurableSet
  have hs : A ⊆ ⋃ b, T b ⁻¹' H := by
    intro u hu
    obtain ⟨b,hb⟩ := exists_sign_hullHit hd y u
    exact mem_iUnion.mpr ⟨b,hb,fun i hi => chooseSign_mem_macbeath _ (hu i hi)⟩
  have hfin : ν H ≠ ⊤ := by
    refine measure_ne_top_of_subset inter_subset_right ?_
    unfold ν A
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => (isCompact_macbeath hC y).measure_ne_top
  have hf : ν (⋃ b, T b ⁻¹' H) ≠ ⊤ :=
    (measure_iUnion_fintype_le ν _).trans_lt (ENNReal.sum_lt_top.mpr fun b _ => by
      rw [he]; exact lt_top_iff_ne_top.mpr hfin) |>.ne
  rw [← measureReal_pi_const μ _ ι]
  refine (measureReal_mono hs hf).trans ((measureReal_iUnion_fintype_le _).trans_eq ?_)
  simp only [Measure.real,he,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rfl

end KiwiLean.R191
end
