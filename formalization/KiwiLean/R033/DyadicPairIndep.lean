import KiwiLean.R033.UnzipBlocks

/-! Independence of two independent copies read side by side. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem dyadic_pair_indep (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W) :
    iIndepFun (fun (i : ℕ) (z : DyadicWorld F × DyadicWorld F) => (z.1 i,z.2 i)) (W.prod W) := by
  let X := fun (i : ℕ) => SignBlock F (2^i)
  let m := fun (i : ℕ) => W.map (fun z => z i)
  have prob (i : ℕ) : IsProbabilityMeasure (m i) :=
    ⟨by unfold m; rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ]; simp⟩
  have p (i : ℕ) : MeasurePreserving (fun z : DyadicWorld F => z i) W (m i) :=
    ⟨measurable_pi_apply _,rfl⟩
  apply iIndepFun_iff_finset.mpr
  intro s
  let Xs := fun i : s => X i.val
  let ms := fun i : s => m i.val
  let read := fun z : DyadicWorld F => fun i : s => z i.val
  have law : MeasurePreserving read W (Measure.pi ms) :=
    ⟨Measurable.of_eval (fun _ => measurable_pi_apply _),
      ((ind.precomp (g:=fun i : s => i.val) Subtype.val_injective).hasLaw_pi
        (fun i : s => (p i.val).hasLaw)).map_eq⟩
  let g := fun i : s => fun z : DyadicWorld F × DyadicWorld F => (z.1 i.val,z.2 i.val)
  have pair (i : s) : MeasurePreserving (g i) (W.prod W) ((ms i).prod (ms i)) :=
    (p i.val).prod (p i.val)
  change iIndepFun g _
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (pair i).measurable.aemeasurable)).mpr
  simp_rw [fun i => (pair i).map_eq]
  exact ((unzipBlocks_preserving Xs Xs ms ms).symm.comp (law.prod law)).map_eq

#print axioms dyadic_pair_indep
end KiwiLean.R033
