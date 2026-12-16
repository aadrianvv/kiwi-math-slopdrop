import KiwiLean.R191.FacetEvents
import KiwiLean.R191.FacetOrientation

/-!
# R191 (8) from (6) on a convex body

For the concrete shell of visible supporting d-subsets, no separate
hypotheses on pair probabilities, support, measurability of events or
orientations are needed. The nonempty section of a contributing pair
determines a fixed exterior cut: replacing the last block does not change
the oriented hyperplane through the first d points.
-/

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : Set E} {t : ℝ} {d n k : ℕ}

theorem facetEvent_tuple {I : Finset (Fin n)} {x : E} {y : Fin n → E}
    (h : (x,y) ∈ facetEvent μ K t I) {a : Fin k → Fin n} (ha : ∀ i, a i ∈ I) :
    (fun i => y (a i)) ∈ capTuples μ K (ENNReal.ofReal t) k x := by
  obtain ⟨p,hp,hx,hy,hI,_,hout,_⟩ := (mem_facetEvent μ K t).mp h
  exact ⟨_, (mem_smallCaps_iff_normalized μ).mpr ⟨p,hp,rfl⟩, ⟨hx,hout.le⟩,
    fun i => ⟨(hy (a i)).1,(hI _ (ha i)).le⟩⟩

omit [μ.IsAddHaarMeasure] in
/-- Only one of the two caps is needed for the avoidance estimate.
Positivity at x is what identifies the *side* of the hyperplane. -/
theorem facetEvent_avoided_cut (hK : IsClosed K) (hvol : μ K ≠ ∞)
    {I : Finset (Fin n)} (hi : I.card = Module.finrank ℝ E) {x : E} {y : Fin n → E}
    (h : (x,y) ∈ facetEvent μ K t I) :
    ∃ C : Set E, MeasurableSet C ∧ (n*t ≤ 1 ∨ t/2 ≤ (μ.restrict K).real C) ∧
      ∀ y', (x,y') ∈ facetEvent μ K t I → (∀ i ∈ I, y i = y' i) → ∀ i, y' i ∉ C := by
  obtain ⟨p,_,_,_,hp,ha,hout,hlo⟩ := (mem_facetEvent μ K t).mp h
  let C := {z | z ∈ K ∧ p.2 < p.1 z}
  have hC : MeasurableSet C :=
    hK.measurableSet.inter (isOpen_lt continuous_const p.1.continuous).measurableSet
  have hc : C ⊆ K := fun _ h => h.1
  refine ⟨C,hC,?_,?_⟩
  · rcases hlo with hl|hl
    · exact Or.inl hl
    right
    rw [measureReal_restrict_apply hC, Set.inter_eq_self_of_subset_left hc, Measure.real_def]
    have hfin := (measure_mono hc).trans_lt (lt_top_iff_ne_top.mpr hvol)
    exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hl.le
  · intro y' hy' he i hi'
    obtain ⟨p',_,_,hyi,hp',_,hout',_⟩ := (mem_facetEvent μ K t).mp hy'
    have hpp : ∀ j ∈ I, p'.2 = p'.1 (y j) := by
      intro j hj
      rw [he j hj]
      exact hp' j hj
    exact (hyi i).2.not_gt ((strictCut_iff_of_spanning (facetTuple_spans hi ha)
      hp hpp hout hout' (y' i)).mp hi'.2)

/-- The three-block witness of §4 follows from the actual supporting-cut
conditions and affine independence. -/
theorem facet_shell_witness (hK : IsClosed K) (hvol : μ K ≠ ∞)
    (hd : d = Module.finrank ℝ E) (n : ℕ) (t : ℝ) :
    ShellWitness (μ.restrict K) d t (capTuples μ K (ENNReal.ofReal t))
      (facetEvent μ K t (n := n)) := by
  rintro l _ ⟨I,J⟩ hp
  obtain ⟨hi,hj,hl⟩ := mem_overlapPairs.mp hp
  obtain ⟨e,heI,heJ,hcover,_⟩ := exists_overlap_order hi hj hl
  refine ⟨e, .of_forall fun x => .of_forall fun p => ?_⟩
  rintro ⟨r,h₁,h₂⟩
  have hI := facetEvent_tuple μ h₁ (a := fun i => e (.inl (.inl i))) heI
  have hJ := facetEvent_tuple μ h₂ (a := fun i => e (.inl (.inr i))) heJ
  simp only [joinBlocks, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at hI hJ
  refine ⟨hI,?_,?_⟩
  · by_cases hq : d-l = 0
    · simp [freshTest, hq]
    · simpa only [freshTest, ite_eq_right hq] using hJ
  · obtain ⟨C,hC,hc,havoid⟩ := facetEvent_avoided_cut μ hK hvol (hi.trans hd) h₁
    refine ⟨C,hC,hc,?_⟩
    rintro r' ⟨h₁',_⟩ i _
    have he : ∀ j ∈ I, joinBlocks e (p,r) j = joinBlocks e (p,r') j := by
      intro j hj'
      obtain ⟨a,rfl⟩ := hcover j hj'
      simp only [joinBlocks, Equiv.symm_apply_apply, Sum.elim_inl]
    have hn := havoid _ h₁' he (e (.inr i))
    simpa only [joinBlocks, Equiv.symm_apply_apply, Sum.elim_inr, Set.mem_compl_iff] using hn

/-- Real volume of the common-cap fibre Vₜ. -/
def partnerVolume (K : Set E) (t : ℝ) (x : E) :=
  μ.real (capPartners μ K (ENNReal.ofReal t) x)

theorem partnerVolume_memLp (hK : IsClosed K) (hvol : μ K = 1) (t : ℝ) :
    MemLp (partnerVolume μ K t) 2 (μ.restrict K) := by
  let : IsProbabilityMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ, hvol]⟩
  have hm : Measurable (partnerVolume μ K t) :=
    (measurable_capPartners_volume μ hK _).ennreal_toReal
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x => ?_)
  have hsub : capPartners μ K (ENNReal.ofReal t) x ⊆ K := by
    rintro z ⟨C,hC,_,hz⟩
    exact smallCaps_subset hC hz
  rw [partnerVolume, Real.norm_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub (by simp [hvol])).trans_eq (by simp [Measure.real_def,hvol])

/-- The two inequalities from (6), stated for the actual fibre volume. -/
structure CapMoments (K : Set E) (t w B : ℝ) : Prop where
  first : (∫ x, partnerVolume μ K t x ∂μ.restrict K) ≤ B * t * w
  second : (∫ x, partnerVolume μ K t x ^ 2 ∂μ.restrict K) ≤ B * t^2 * w

theorem tupleEstimates_of_capMoments (hK : IsClosed K) (hc : Convex ℝ K)
    (hvol : μ K = 1) (hd : d = Module.finrank ℝ E) (ht : 0 ≤ t) {w B : ℝ}
    (hm : CapMoments μ K t w B) :
    TupleEstimates (μ.restrict K) d t w (tupleConstant d : ℝ) B
      (capTuples μ K (ENNReal.ofReal t)) (partnerVolume μ K t) := by
  let : IsProbabilityMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ, hvol]⟩
  have hv := partnerVolume_memLp μ hK hvol t
  refine ⟨hv.integrable one_le_two,hv.integrable_sq,hm.first,hm.second,?_⟩
  subst d
  intro k hk hkd
  exact .of_forall (real_capTuples_le μ hK hc (by simp [hvol]) ht hk hkd)

/-- **R191 (8), concrete version**. The first- and second-moment estimates
on the actual common-cap fibre are the only nontrivial inputs. -/
theorem facet_second_moment (hK : IsClosed K) (hc : Convex ℝ K)
    (hvol : μ K = 1) (hd : d = Module.finrank ℝ E) (hd' : 1 ≤ d) (hn : 4*d ≤ n)
    (ht : 0 ≤ t) {w B : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ B)
    (hm : CapMoments μ K t w B) :
    (∫ z, shellCount d (facetEvent μ K t (n := n)) z ^ 2
      ∂(μ.restrict K).prod (iid (μ.restrict K) n)) ≤
      momentFactor d (tupleConstant d) B * (1+n*t)^(2*d) * Real.exp (-(n*t/4)) * w := by
  let : IsProbabilityMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ, hvol]⟩
  have htc : 1 ≤ (tupleConstant d : ℝ) := by
    have hdp : 0 < d := hd'
    have : 0 < tupleConstant d := by unfold tupleConstant; positivity
    exact_mod_cast (show 1 ≤ tupleConstant d from this)
  exact shell_second_moment_le hd' hn ht hw htc hb
    (tupleEstimates_of_capMoments μ hK hc hvol hd ht hm)
    (fun I _ => measurableSet_facetEvent μ t hK I)
    (facet_shell_witness μ hK (by simp [hvol]) hd n t)

end KiwiLean.R191
