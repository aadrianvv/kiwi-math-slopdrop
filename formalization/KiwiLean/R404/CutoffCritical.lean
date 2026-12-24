import KiwiLean.R404.CutoffAtoms

/-! # Critical quadrature with a spacing constraint

The integral of a sum over separated subsets is within the
collision price of the actual fixed-cutoff probability. The signs
of the comparison are uniform over all local tests. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal Topology Classical

def separated (F : Finset Site) (r : ℕ) :=
  F.powerset.filter fun B : Finset Site => (B:Set Site).Pairwise fun i j => r < latticeDist i j

def criticalSum (F : Finset Site) (r t : ℕ) (q : Bias) (E : Set Config) :=
  ∫ w, ∑ B ∈ separated F r, score q (pool F t w) w E B ∂(siteLaw half)

theorem measurable_mask (F : Finset Site) (t : ℕ) (D : Finset (Finset Site)) :
    MeasurableSet {p | active F t p ∈ D} := by
  have eq : {p | active F t p ∈ D} = ⋃ B ∈ D, ⋂ i : Site, {p | i ∈ active F t p ↔ i ∈ B} := by
    ext p
    simp only [mem_ofPred,mem_iUnion,mem_iInter,← Finset.ext_iff]
    simp
  rw [eq]
  apply MeasurableSet.iUnion
  intro B
  apply MeasurableSet.iUnion
  intro _
  apply MeasurableSet.iInter
  intro i
  by_cases h : i ∈ B
  · simpa only [h,iff_true] using mem_active F t i
  simp only [h,iff_false]
  exact (mem_active F t i).compl

def restricted (F : Finset Site) (r t : ℕ) (E : Set Config) : Set (Config × Config) :=
  {p | active F t p ∈ separated F r ∧ after F t p ∈ E}

theorem critical_sum_eq (F : Finset Site) (r t : ℕ) (q : Bias) {E : Set Config}
    (me : MeasurableSet E) :
    criticalSum F r t q E =
      ((siteLaw half).prod (siteLaw q)).real (restricted F r t E) := by
  have m : MeasurableSet (restricted F r t E) :=
    (measurable_mask F t (separated F r)).inter (measurable_after F t me)
  rw [measureReal_def,Measure.prod_apply m,← integral_toReal
    (measurable_measure_prodMk_left m).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)]
  exact integral_congr_ae (Eventually.of_forall fun w =>
    (row_score q (pool F t w) w E (separated F r)).symm)

theorem restrict_or_collide (F : Finset Site) (r t : ℕ) (E : Set Config) :
    after F t ⁻¹' E ⊆ restricted F r t E ∪ collision F r t := by
  intro p h
  by_cases bad : p ∈ collision F r t
  · exact Or.inr bad
  refine Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩,h⟩
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  intro i hi j hj ne
  obtain ⟨hi,fi⟩ := Finset.mem_filter.mp (show i ∈ active F t p from hi)
  obtain ⟨hj,fj⟩ := Finset.mem_filter.mp (show j ∈ active F t p from hj)
  obtain ⟨mi,pi⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,pj⟩ := Finset.mem_filter.mp hj
  exact lt_of_not_ge fun near => bad (mem_collision mi ne near ⟨⟨pi,pj⟩,fi,fj⟩)

theorem cost_bracket (F : Finset Site) (e η : ℝ) (i : ℕ) {E : Set Config}
    (me : MeasurableSet E) (reads : ∀ a b : Config, EqOn a b F → (a ∈ E ↔ b ∈ E)) :
    let R := meshRadius i
    let V := criticalSum F ⌊η*R⌋₊ (microRadius e R) (fire R) E
    let P := markLaw.real {m | signedCut (rate R) (rate_nonneg _) (selected e R) m (-1) ∈ E}
    V ≤ P ∧ P ≤ V + markLaw.real (badPair F R e η) := by
  intro R V P
  dsimp only [V,P,R]
  rw [critical_sum_eq _ _ _ _ me,response_mass F e i E me reads,badPair,
    ← map_measureReal_apply (frame_preserving _).measurable (measurable_collision ..),
    (frame_preserving _).map_eq]
  exact ⟨measureReal_mono (fun _ h => h.2),
    (measureReal_mono (restrict_or_collide ..)).trans (measureReal_union_le ..)⟩

#print axioms cost_bracket
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
