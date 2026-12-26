import KiwiLean.R033.SecondSignLaw

/-! Add an unused independent coordinate to each Brownian sample. The visible coordinate is the second one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def secondBrown (F : FBM.{0} (1/2)) : FBM.{0} (1/2) where
  Ω := F.Ω × F.Ω
  μ := F.μ.prod F.μ
  B := fun t w => F.B t w.2
  measurable := fun t => (F.measurable t).comp measurable_snd
  paths := fun w => F.paths w.2
  centered := fun t => by
    rw [integral_fun_snd,F.centered,smul_zero]
  second := fun x y hx hy => by
    rw [integral_fun_snd (fun w => F.B x w * F.B y w),probReal_univ,one_smul,F.second x y hx hy]
  gaussian := by
    constructor
    intro I
    let g := fun w => fun i : I => F.B i.val w
    have mg : Measurable g := Measurable.of_eval (fun _ => F.measurable _)
    have ps : MeasurePreserving Prod.snd (F.μ.prod F.μ) F.μ := measurePreserving_snd
    change HasGaussianLaw (g ∘ Prod.snd) _
    refine ⟨(mg.comp measurable_snd).aemeasurable,?_⟩
    rw [←Measure.map_map mg measurable_snd,ps.map_eq]
    exact (F.gaussian.hasGaussianLaw I).isGaussian_map

theorem secondBrown_pulse (F : FBM.{0} (1/2)) (i : ℕ) (R : ℝ) (w : F.Ω × F.Ω) (t : ℝ) :
    ordinaryRefPulse (secondBrown F) i R w t = ordinaryRefPulse F i R w.2 t := rfl

#print axioms secondBrown_pulse
end KiwiLean.R033
