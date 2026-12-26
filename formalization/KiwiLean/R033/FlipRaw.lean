import KiwiLean.R033.SecondMarkLimits

/-! Reflect the raw coefficients without changing either of the reference processes. This is used only for local decisions that do not require a bound on the coupling error. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def flipBlock (F : FBM (1/2)) (i : ℕ) (z : SignBlock F (2^i)) : SignBlock F (2^i) :=
  (z.1,(-z.2.1.1,z.2.1.2),(-z.2.2.1,z.2.2.2))

def flipRaw (F : FBM (1/2)) (z : DyadicWorld F) : DyadicWorld F :=
  fun i => flipBlock F i (z i)

theorem flipBlock_meas (F : FBM (1/2)) (i : ℕ) : Measurable (flipBlock F i) := by
  let n := 2^i
  let g := fun z : (Fin n → ℝ) × (Fin n → ℝ) => (-z.1,z.2)
  have mg : Measurable g := measurable_fst.neg.prodMk measurable_snd
  have mg' : Measurable (show PairPaths n → PairPaths n from g) := mg
  exact measurable_fst.prodMk ((mg'.comp measurable_snd.fst).prodMk (mg'.comp measurable_snd.snd))

theorem flipRaw_meas (F : FBM (1/2)) : Measurable (flipRaw F) :=
  Measurable.of_eval fun i => (flipBlock_meas F i).comp (measurable_pi_apply i)

theorem flipRaw_stream (F : FBM (1/2)) (z : DyadicWorld F) (j : ℕ) :
    ordinaryPhysicalStream F (flipRaw F z) j = -ordinaryPhysicalStream F z j := by
  obtain ⟨⟨i,v⟩,rfl⟩ := dyadSiteEquiv.surjective j
  rw [ordinaryPhysicalStream,ordinaryPhysicalStream,flattenDyads_site,flattenDyads_site]
  unfold dyadRawProjection interleavePair
  generalize v.modNat = a
  fin_cases a <;> rfl

theorem flipRaw_ordered (F : FBM (1/2)) (n : ℕ) (v : Bool)
    (z : Fin 3 → DyadicWorld F) (i : ℕ) :
    orderedDegree F n v (flipRaw F ∘ z) i = -orderedDegree F n v z i := by
  simp only [orderedDegree,degreeAssembly,threePiece,Function.comp_apply,flipRaw_stream]
  split_ifs <;> rfl

theorem flipRaw_indep (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W) :
    iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) (W.map (flipRaw F)) := by
  let V := W.map (flipRaw F)
  let : IsProbabilityMeasure V :=
    ⟨by unfold V; rw [Measure.map_apply (flipRaw_meas _) MeasurableSet.univ]; simp⟩
  let g := fun i z => flipRaw F z i
  have iid : iIndepFun g W := ind.comp (flipBlock F) (flipBlock_meas F)
  have m (i) : Measurable (g i) := (measurable_pi_apply i).comp (flipRaw_meas _)
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_pi_apply _)).mpr
  change V.map id = Measure.infinitePi (fun i => V.map (fun z => z i))
  have eq (i : ℕ) : V.map (fun z => z i) = W.map (g i) :=
    Measure.map_map (measurable_pi_apply i) (flipRaw_meas _)
  simp_rw [Measure.map_id,eq]
  exact iid.map_fun_eq_infinitePi_map m

#print axioms flipRaw_indep
end KiwiLean.R033
