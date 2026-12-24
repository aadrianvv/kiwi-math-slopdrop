import KiwiLean.R191.GateFibre
import KiwiLean.R191.PoissonLaw

/-!
# R191: response and correlation of the signed gate tests

For each label isolate its coordinate by the product law, then apply the
one-variable estimates, independently of what the other labels do. The
gap hypothesis is only almost everywhere in the random variables; the
comparison with the negative tip is deterministic.
-/

set_option autoImplicit false
open MeasureTheory Finset

noncomputable section

namespace KiwiLean.R191.GatePack

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {C D : Set E} {d m : ℕ} {u : ℝ}
  (P : GatePack μ C d u) [IsProbabilityMeasure μ]

private theorem insert_measurable (j : Fin (m+1)) (y : Fin m → E) :
    Measurable (fun x => j.insertNth (α := fun _ => E) x y) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => E) j).symm.measurable.comp
    measurable_prodMk_right

omit [MeasurableSpace E] in
private theorem range_insert (j : Fin (m+1)) (x : E) (y : Fin m → E) :
    Set.range (j.insertNth (α := fun _ => E) x y) = insert x (Set.range y) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    cases i using j.succAboveCases <;> simp
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨j, by simp⟩
    · exact ⟨j.succAbove i, by simp⟩

private theorem pair_fibre (Q : GatePack μ D d u) (hu : 0 < u)
    (j : Fin (m+1)) {a : E} (ha : a ∉ D) (y : Fin m → E) :
    P.fibre j (Q.test m) y ≤ 2 * μ.real (C ∩ D) := by
  by_cases h : P.occupied y
  · rw [P.fibre_occupied j _ h]
    let H (x : E) := Q.test m (j.insertNth (α := fun _ => E) x y)
    have hH : MemLp H 2 μ :=
      MemLp.of_bound ((Q.test_measurable m).comp (insert_measurable j y)).aestronglyMeasurable 1
        (.of_forall fun x => by
          simpa only [Real.norm_eq_abs] using Q.test_abs hu m (j.insertNth (α := fun _ => E) x y))
    refine P.charge_cross hu hH (fun _ => Q.test_abs hu m _) Q.measurable_cap
      (a := a) (fun x hx => Q.test_congr ?_)
    intro i
    cases i using j.succAboveCases
    · exact Or.inr (by simpa only [Fin.insertNth_apply_same] using And.intro hx ha)
    · exact Or.inl (by simp)
  rw [P.fibre_empty j _ h]
  exact mul_nonneg (by norm_num) measureReal_nonneg

/-- An intersection bound even on the diagonal, with no assumption that
the two packs are arranged compatibly. -/
theorem test_pair (Q : GatePack μ D d u) (hu : 0 < u) (m : ℕ) (hD : μ.real D < 1) :
    (∫ z, P.test m z * Q.test m z ∂iid μ (m+1)) ≤ 2*((m:ℝ)+1) * μ.real (C ∩ D) := by
  obtain ⟨a,ha⟩ : ∃ a : E, a ∉ D := by
    by_contra! h
    have he : D = Set.univ := Set.eq_univ_of_forall h
    simp [he] at hD
  have hh (j : Fin (m+1)) : (∫ y, P.fibre j (Q.test m) y ∂iid μ m) ≤ 2 * μ.real (C ∩ D) := by
    have h := integral_mono (P.fibre_integral hu j (Q.test_memLp hu m)).1
      (integrable_const _) (P.pair_fibre Q hu j ha)
    simpa only [integral_const,probReal_univ,one_smul] using h
  have he : (∫ z, P.test m z * Q.test m z ∂iid μ (m+1)) =
      ∫ z, Q.test m z * P.test m z ∂iid μ (m+1) :=
    integral_congr_ae (.of_forall fun _ => mul_comm _ _)
  rw [he,P.test_integral hu (Q.test_memLp hu m)]
  refine (sum_le_sum (s := univ) (fun j _ => hh j)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  ring

variable {F : Set E → ℝ}

/-- The geometric comparison used in the response theorem. -/
def Gap (F : Set E → ℝ) (m : ℕ) : Prop :=
  ∀ᵐ z ∂μ.prod (iid μ m), P.occupied z.2 → z.1 ∈ P.plus → ∀ w ∈ P.minus,
    F (insert w (Set.range z.2)) + 1 ≤ F (insert z.1 (Set.range z.2))

private theorem response_fibre (hu : 0 < u) (hF : Regular F (m+1))
    (hgap : P.Gap F m) (b : ℝ) (j : Fin (m+1)) :
    u * (iid μ m).real {y | P.occupied y} ≤
      ∫ y, P.fibre j (fun z => sample F (m+1) z - b) y ∂iid μ m := by
  have hi : MemLp (fun z => sample F (m+1) z - b) 2 (iid μ (m+1)) :=
    (hF.sample_memLp μ).sub (memLp_const b)
  have he : ∀ᵐ y ∂iid μ m, ∀ᵐ x ∂μ, P.occupied y → x ∈ P.plus → ∀ w ∈ P.minus,
      F (insert w (Set.range y)) + 1 ≤ F (insert x (Set.range y)) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hgap)
  rw [mul_comm u,← smul_eq_mul,← integral_indicator_const _ P.occupied_measurable]
  refine integral_mono_ae ((integrable_const _).indicator P.occupied_measurable)
    (P.fibre_integral hu j hi).1 ?_
  filter_upwards [he] with y hy
  by_cases h : P.occupied y
  · rw [Set.indicator_of_mem (show y ∈ {y | P.occupied y} from h),P.fibre_occupied j _ h]
    let H (x : E) := sample F (m+1) (j.insertNth (α := fun _ => E) x y)
    have hh : MemLp H 2 μ := by
      obtain ⟨c,hc⟩ := hF.bounded
      exact MemLp.of_bound (hF.meas.comp (insert_measurable j y)).aestronglyMeasurable c
        (.of_forall fun _ => hc _)
    refine P.charge_gap hu (((hh.sub (memLp_const b))).integrable one_le_two) ?_
    filter_upwards [hy] with x hx
    intro hx' w hw
    simp only [sample,range_insert]
    linarith [hx h hx' w hw]
  rw [Set.indicator_of_notMem (show y ∉ {y | P.occupied y} from h),P.fibre_empty j _ h]

/-- Every tip label gives the same positive contribution after averaging
the old sample. Centering F by its expectation costs nothing. -/
theorem test_response (hu : 0 < u) (hF : Regular F (m+1)) (hgap : P.Gap F m) :
    ((m:ℝ)+1) * u * (iid μ m).real {y | P.occupied y} ≤
      ∫ z, (sample F (m+1) z - ∫ w, sample F (m+1) w ∂iid μ (m+1)) *
        P.test m z ∂iid μ (m+1) := by
  let b := ∫ w, sample F (m+1) w ∂iid μ (m+1)
  have hi : MemLp (fun z => sample F (m+1) z - b) 2 (iid μ (m+1)) :=
    (hF.sample_memLp μ).sub (memLp_const b)
  rw [P.test_integral hu hi]
  refine le_trans ?_ (sum_le_sum (s := univ) fun j _ => P.response_fibre hu hF hgap b j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,mul_assoc]

end KiwiLean.R191.GatePack
