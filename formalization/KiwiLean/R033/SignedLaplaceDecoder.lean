import KiwiLean.R033.SignedLaplaceCompact
import KiwiLean.R033.PhysicalTerminalFour

/-! The terminal read on the logarithmic clock determines the entire
signed-frequency function. The inverse is measurable globally and is
continuous on each bounded compact family. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def laplaceObserve (y : C(ℝ,ℝ)) : C(ℝ,ℝ) where
  toFun t := sqrt 2 * exp (-t/2) * y (exp (-t))
  continuous_toFun := by fun_prop

theorem laplaceObserve_cont : Continuous laplaceObserve := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(ℝ,ℝ) × ℝ => sqrt 2 * exp (-p.2/2) * p.1 (exp (-p.2)))
  fun_prop

def laplaceFamily := ⋃ n : ℕ, laplaceCompact n

theorem laplaceFamily_meas : MeasurableSet laplaceFamily :=
  MeasurableSet.iUnion fun _ => (laplace_compact _).isClosed.measurableSet

theorem laplaceCompact_sub (D : ℝ) : laplaceCompact D ⊆ laplaceFamily := by
  rintro y ⟨a,b,ha,hb,e⟩
  obtain ⟨n,hn⟩ := exists_nat_ge D
  exact mem_iUnion.mpr ⟨n,a,b,ha.trans hn,hb.trans hn,e⟩

theorem laplace_embedding : MeasurableEmbedding (laplaceFamily.domRestrict laplaceObserve) := by
  apply ContinuousOn.measurableEmbedding laplaceFamily_meas laplaceObserve_cont.continuousOn
  intro y hy z hz eq
  obtain ⟨_,a,b,_,_,rfl⟩ := mem_iUnion.mp hy
  obtain ⟨_,c,d,_,_,rfl⟩ := mem_iUnion.mp hz
  apply laplaceRead_unique
  intro w wp
  have E := DFunLike.congr_fun eq (-log w)
  simp only [laplaceObserve,ContinuousMap.coe_mk,neg_neg,exp_log wp] at E
  exact mul_left_cancel₀ (by positivity : sqrt 2 * exp (log w / 2) ≠ 0) E

theorem exists_laplace_decoder :
    ∃ d : C(ℝ,ℝ) → C(ℝ,ℝ), Measurable d ∧
      (∀ y ∈ laplaceFamily, d (laplaceObserve y) = y) ∧ (∀ y, d y ∈ laplaceFamily) := by
  have ne : Nonempty laplaceFamily :=
    ⟨⟨laplaceRead 0 0,laplaceCompact_sub ‖(0 : LaplaceDual)‖ ⟨0,0,le_rfl,le_rfl,rfl⟩⟩⟩
  refine ⟨fun y => (laplace_embedding.invFun y).val,
    measurable_subtype_coe.comp laplace_embedding.measurable_invFun,?_,fun y =>
      (laplace_embedding.invFun y).property⟩
  intro y hy
  exact congrArg Subtype.val (laplace_embedding.leftInverse_invFun ⟨y,hy⟩)

def laplaceDecode : C(ℝ,ℝ) → C(ℝ,ℝ) := exists_laplace_decoder.choose

theorem laplaceDecode_meas : Measurable laplaceDecode := exists_laplace_decoder.choose_spec.1

theorem laplaceDecode_observe {y : C(ℝ,ℝ)} (hy : y ∈ laplaceFamily) :
    laplaceDecode (laplaceObserve y) = y := exists_laplace_decoder.choose_spec.2.1 y hy

theorem laplaceDecode_mem (y : C(ℝ,ℝ)) : laplaceDecode y ∈ laplaceFamily :=
  exists_laplace_decoder.choose_spec.2.2 y

#print axioms laplaceDecode_observe
end KiwiLean.R033
