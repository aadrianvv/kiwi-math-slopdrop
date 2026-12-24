import KiwiLean.R404.CutoffCellSum

/-! # The mixed void probabilities are critical Laplace transforms -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric Snapshot
open scoped ENNReal NNReal Topology Classical

def pass (B : Finset Site) (r : ℕ) (E : Set Config) : Set (Config × Config) :=
  {p | mask r B p.1 ∈ E}

def absent (M r n : ℕ) (j : Site) : Set (Config × Config) :=
  {p | j ∉ markedCells M r n p}

def register (M r n : ℕ) (A B : Finset Site) : Set (Config × Config) :=
  {p | (∀ j ∈ A, p ∈ absent M r n j) ∧ (∀ j ∈ B, p ∉ absent M r n j)}

theorem pass_meas (B : Finset Site) (r : ℕ) {E : Set Config} (me : MeasurableSet E) :
    MeasurableSet (pass B r E) := by
  have mask_meas : Measurable (mask r B) := by
    apply Measurable.of_eval
    intro i
    by_cases h : cell r i ∈ B
    · simp [mask,h]
    simpa [mask,h] using (measurable_pi_apply (X:=fun _ : Site => Bool) i)
  exact (mask_meas.comp measurable_fst) me

theorem absent_meas (M r n : ℕ) (j : Site) : MeasurableSet (absent M r n j) := by
  have eq : absent M r n j = (⋃ z : Site, {p | z ∈ active (whole M r) n p} ∩
      {p | cell r z = j})ᶜ := by
    ext; simp [absent,markedCells,Finset.mem_image]
  rw [eq]
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro z
  apply (mem_active _ _ _).inter
  by_cases h : cell r z = j <;> simp [h]

theorem register_meas (M r n : ℕ) (A B : Finset Site) : MeasurableSet (register M r n A B) := by
  have eq : register M r n A B =
      (⋂ j ∈ A, absent M r n j) ∩ ⋂ j ∈ B, (absent M r n j)ᶜ := by
    ext;simp [register]
  rw [eq]
  exact (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => absent_meas ..).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => (absent_meas ..).compl)

def countCells (r n : ℕ) (D : Finset Site) (w : Config) : ℕ :=
  ∑ j ∈ D, (candidates r n w j).card

def transform (r n : ℕ) (B D : Finset Site) (E : Set Config) (s : ℝ) :=
  ∫ w, maskValue r B w E (Real.exp (-s*(countCells r n D w:ℝ))) ∂siteLaw half

theorem void_weight (R : ℝ) (r n : ℕ) (D : Finset Site) (w : Config) :
    (siteLaw (fire R)).real (pattern (candidates r n w) D ∅) =
      Real.exp (-(rate R)*(countCells r n D w:ℝ)) := by
  have eq : 1-(fire R:ℝ) = Real.exp (-(rate R)) := by
    change 1-(1-Real.exp (-(rate R*1))) = _
    rw [mul_one,sub_sub_cancel]
  rw [pattern_price _ _ (candidates_disjoint ..)]
  simp only [productWeight,Finset.notMem_empty,ite_false,voidProb,eq,Finset.prod_pow_eq_pow_sum,
    countCells]
  rw [← Real.exp_nat_mul,mul_comm]

theorem void_eq {M : ℕ} (R : ℝ) (r n : ℕ) (B : Finset Site) {D : Finset Site}
    (sub : D ⊆ labels M) {E : Set Config} (me : MeasurableSet E) :
    (pairMeasure R).real (pass B r E ∩ register M r n D ∅) =
      transform r n B D E (rate R) := by
  have m := (pass_meas B r me).inter (register_meas M r n D ∅)
  rw [pairMeasure,measureReal_def,Measure.prod_apply m,← integral_toReal
    (measurable_measure_prodMk_left m).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have eq : Prod.mk w ⁻¹' (pass B r E ∩ register M r n D ∅) =
      if mask r B w ∈ E then pattern (candidates r n w) D ∅ else ∅ := by
    ext a
    by_cases h : mask r B w ∈ E
    · simp only [pass,register,mem_preimage,mem_inter_iff,mem_ofPred,h,true_and,
        Finset.notMem_empty,IsEmpty.forall_iff,implies_true,and_true,ite_true,pattern]
      apply forall₂_congr
      intro j hj
      simpa only [absent,mem_ofPred,records,Finset.notMem_empty,ite_false] using (cell_absent w a (sub hj)).symm
    simp [pass,h]
  dsimp only
  rw [eq]
  by_cases h : mask r B w ∈ E
  · rw [ite_eq_left h,maskValue,ite_eq_left h]
    exact void_weight ..
  simp [maskValue,h]

#print axioms void_eq
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
