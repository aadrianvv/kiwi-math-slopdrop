import KiwiLean.R033.ExteriorOU
import KiwiLean.R033.ExteriorRatio

/-! The stationary auxiliary path on the negative half-line needs
only a weighted norm. Slepian comparison with a single Lamperti path
bounds both tails by a Brownian unit-ball tail. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def exteriorSide (G : PathLaw stationary) (σ D : ℝ) :=
  {z | ∀ t, t ≤ 0 → σ*G.X t z ≤ ouGain 0 t*D}

def exteriorEnvelope (G : PathLaw stationary) (D : ℝ) :=
  exteriorSide G 1 D ∩ exteriorSide G (-1) D

theorem exteriorSide_grid (G : PathLaw stationary) (σ D : ℝ) :
    let T := Iic (0:ℝ)
    let t := fun i : ℕ => (TopologicalSpace.denseSeq T i : ℝ)
    exteriorSide G σ D = {z | ∀ i, σ*G.X (t i) z ≤ ouGain 0 (t i)*D} := by
  intro T t
  ext z
  constructor
  · exact fun hz i => hz _ (TopologicalSpace.denseSeq T i).2
  intro hz x hx
  exact (TopologicalSpace.denseRange_denseSeq T).induction_on
    (p:=fun u => σ*G.X u z ≤ ouGain 0 u*D) ⟨x,hx⟩
    (isClosed_le (continuous_const.mul ((G.cont _).comp continuous_subtype_val))
      (by unfold ouGain; fun_prop)) hz

theorem exteriorSide_meas (G : PathLaw stationary) (σ D : ℝ) :
    MeasurableSet (exteriorSide G σ D) := by
  rw [exteriorSide_grid]
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_le ((G.meas _).const_mul _) measurable_const

theorem exteriorEnvelope_meas (G : PathLaw stationary) (D : ℝ) :
    MeasurableSet (exteriorEnvelope G D) :=
  (exteriorSide_meas ..).inter (exteriorSide_meas ..)

theorem exteriorSide_lower (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {σ : ℝ} (unit : σ*σ=1) (D : ℝ) :
    F.μ.real {w | ‖F.block 1 w‖ ≤ D} ≤ G.μ.real (exteriorSide G σ D) := by
  let T := Iic (0:ℝ)
  let t := fun i : ℕ => (TopologicalSpace.denseSeq T i : ℝ)
  let f := fun i => ouGain 0 (t i) * D
  have g : IsGaussianProcess (ouRead F 0) F.μ :=
    (F.gaussian.comp_right (ouClock 0)).smul (ouGain 0)
  have ce (t : ℝ) : (∫ z,ouRead F 0 t z ∂F.μ)=0 := by
    simp [ouRead,integral_const_mul,F.centered]
  rw [exteriorSide_grid]
  apply ge_of_tendsto (finite_test_limit (μ:=G.μ)
    (fun i => (G.meas (t i)).const_mul σ) f)
  apply Eventually.of_forall
  intro S
  let u := fun j : S => t j
  have A := centered_grid g ce (ou_gram_fin F 0) u
  have B := G.scaled (fun _ => σ) u
  simp only [unit,one_mul] at B
  have cmp := slepian_barrier A B (fun i => by simp [ouCov,stationary])
    (fun i j => ou_cov_le_stationary _ _) (fun i : S => f i)
  have mg : Measurable (fun z i => σ*G.X (u i) z) :=
    Measurable.of_eval fun i => (G.meas _).const_mul _
  rw [←orthant_law (gaussian_grid g u).aemeasurable,←orthant_law mg.aemeasurable] at cmp
  apply le_trans _ cmp
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz i
  have ti : u i ≤ 0 := (TopologicalSpace.denseSeq T i).2
  let v : Set.Icc (0:ℝ) 1 := ⟨ouClock 0 (u i),(exp_pos _).le,
    exp_le_one_iff.mpr (sub_nonpos.mpr ti)⟩
  have x : F.B (ouClock 0 (u i)) z ≤ D := by
    have le := (le_abs_self _).trans (((F.block 1 z).norm_coe_le_norm v).trans hz)
    simpa only [block,ContinuousMap.coe_mk,one_mul,v] using le
  exact mul_le_mul_of_nonneg_left x (exp_pos _).le

#print axioms exteriorSide_lower
end KiwiLean.R033
