import KiwiLean.R007.ExponentialMoments
import KiwiLean.R007.DecodedRareTail
import Mathlib.Probability.Distributions.Gaussian.Real
/-! A genuinely fresh first geometric letter may be used for entrance
integration: its lost Gaussian correlation has a bounded all-order price.
This holds under the original retained-law L² likelihood, uniformly over
all temperatures, not by inserting fresh noise after the array comparison. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem exp_seed_memLp_nat (p:ℕ)(pp:0<p):MemLp (fun x:ℝ=>x) p unitExp:=by
  have I:Integrable (fun x:ℝ=>x^p) unitExp:=Integrable.of_integral_ne_zero
    (by rw [unitExp_pow_moment];positivity)
  have J:Integrable (fun x:ℝ=>‖x‖^p) unitExp:=I.congr (unitExp_nonnegative.mono
    (fun x xp=>by change x^p=‖x‖^p;rw [Real.norm_of_nonneg xp]))
  apply (integrable_norm_rpow_iff (f:=fun x:ℝ=>x) measurable_id.aestronglyMeasurable
    (p:= (p:ℝ≥0∞)) (by exact_mod_cast pp.ne') (by simp)).mp
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using J

def freshCellBudget (w:ℝ×ℝ):ℝ:=|w.1|+2+|w.2|

theorem fresh_budget_integrable (v:NNReal)(p:ℕ)(pp:0<p):
    Integrable (fun z=>(freshCellBudget z)^p) (unitExp.prod (gaussianReal 0 v)):=by
  let G:=gaussianReal 0 v
  let ν:=unitExp.prod G
  have A:MemLp (fun z:ℝ×ℝ=>z.1) p ν:=(exp_seed_memLp_nat p pp).comp_measurePreserving
    (measurePreserving_fst (μ:=unitExp) (ν:=G))
  have B:MemLp (fun z:ℝ×ℝ=>z.2) p ν:=(show MemLp (fun x:ℝ=>x) p G from memLp_id_gaussianReal' p (by simp)).comp_measurePreserving
    (measurePreserving_snd (μ:=unitExp) (ν:=G))
  have C:MemLp freshCellBudget p ν:=by
    have eq:((fun z:ℝ×ℝ=>‖z.1‖)+(fun _=>2))+(fun z=>‖z.2‖)=freshCellBudget:=by
      funext z;change ‖z.1‖+2+‖z.2‖=|z.1|+2+|z.2|;rw [Real.norm_eq_abs,Real.norm_eq_abs]
    rw [←eq];exact (A.norm.add (memLp_const (2:ℝ))).add B.norm
  have pos(w:ℝ×ℝ):0≤freshCellBudget w:=by unfold freshCellBudget;positivity
  exact C.integrable_norm_pow'.congr (ae_of_all _ (fun z=>by change ‖freshCellBudget z‖^p=freshCellBudget z^p;rw [Real.norm_of_nonneg (pos z)]))

theorem fresh_letter_uniform_cost {Ω:Type}[MeasurableSpace Ω]{μ ν:Measure Ω}
    [IsProbabilityMeasure μ][IsFiniteMeasure ν]{v:NNReal}(f:Ω→ℝ×ℝ)
    (F:MeasurePreserving f μ (unitExp.prod (gaussianReal 0 v)))
    {K:ℝ≥0∞}(kf:K≠⊤)(bill:PacketL2Bill ν μ K)(p:ℕ)(pp:0<p):
    let B:=fun z=>freshCellBudget (f z)
    (∀ᵐz ∂ν,∀a:ℝ,∀h:0<a,a≤1→
       |a*centeredGeo (expSuccess a h) (rounded a (f z).1)-(f z).2|≤B z) ∧
    ∀ x:ℝ,0<x→ν.real {z|x≤B z} ≤ K.toReal *
      sqrt ((∫w,(freshCellBudget w)^p ∂(unitExp.prod (gaussianReal 0 v)))/x^p):=by
  intro B
  have mb:Measurable freshCellBudget:=by unfold freshCellBudget;fun_prop
  have pn(w:ℝ×ℝ):0≤freshCellBudget w:=by unfold freshCellBudget;positivity
  constructor
  · have H:MeasurePreserving (fun z=>(f z).1) μ unitExp:=measurePreserving_fst.comp F
    have N:=H.quasiMeasurePreserving.ae unitExp_nonnegative
    filter_upwards [(packet_bill_abs kf bill).ae_le N] with z nz a ap a1
    have A:=centered_round_error ap nz
    have T:=abs_sub_le (a*centeredGeo (expSuccess a ap) (rounded a (f z).1)) ((f z).1-1) ((f z).2)
    have S:=abs_sub_le ((f z).1-1) 0 ((f z).2)
    have R:=abs_sub_le (f z).1 0 (1:ℝ)
    simp only [sub_zero,zero_sub,abs_neg,abs_one] at R S
    change _≤|(f z).1|+2+|(f z).2|
    linarith only [A,T,S,R,a1]
  · intro x xp
    have bound: (∫z,B z^p ∂μ)=(∫w,freshCellBudget w^p ∂(unitExp.prod (gaussianReal 0 v))):=
      F.hasLaw.integral_comp (f:=fun w=>freshCellBudget w^p) (mb.pow_const p).aestronglyMeasurable
    exact normalized_packet_tail kf bill B (mb.comp F.measurable) (ae_of_all _ (fun z=>pn _))
      p (F.hasLaw.integrable_comp (fresh_budget_integrable v p pp)) bound.le xp

#print axioms fresh_letter_uniform_cost
end KiwiLean.R007.BlockApprox
