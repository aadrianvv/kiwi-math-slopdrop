import KiwiLean.S0005.AxisPaths
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic

/-! S0005. The scalar mode observations depend measurably only on
the stopped path. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

variable {d : ℕ} (e : Space d)

@[fun_prop] theorem proj_meas : Measurable (proj e) := by
  unfold proj
  fun_prop

@[fun_prop] theorem test_meas (t : Test) : Measurable t.eval := by
  cases t with
  | one => exact measurable_const
  | axis => exact measurable_id
  | belt => change Measurable weight; unfold weight; fun_prop

@[fun_prop] theorem val_meas (i : Mode) : Measurable (val e i) := by
  unfold val wave
  fun_prop

@[fun_prop] theorem value_meas (t : Test) (i : Mode) : Measurable (value e t i) := by
  unfold value
  fun_prop

theorem proj_sqrt {s : ℝ} (hs : 0 < s) (z : Space d) :
    proj e (Real.sqrt s • z) = proj e z := by
  simp only [proj,real_inner_smul_left,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr hs).ne']

theorem value_dilate (t : Test) (i : Mode) {s : ℝ} (hs : 0 < s) (z : Space d) :
    value e t i (Real.sqrt s • z) = (s:ℂ)^i.p * value e t i z := by
  simp only [value,val,proj_sqrt _ hs,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.ofReal_mul,mul_pow]
  rw [pow_mul,←Complex.ofReal_pow,Real.sq_sqrt hs.le]
  ring

@[simp] theorem value_one (i : Mode) (z : Space d) : value e .one i z = val e i z := by
  simp [value,Test.eval]

variable {Ω : Type*}

abbrev obs (W : ℝ → Ω → Space d) (t : ℝ) :=
  Data.atTime (radius W) (direction e W) t

theorem obs_endpoint (W : ℝ → Ω → Space d) (s : ℝ) (t : Test) (a : Mode) (ω : Ω) :
    (obs e W s).endpoint t a ω = value e t a (W s ω) := by
  simp only [obs,Data.endpoint,Data.A,Data.atTime,radius,direction,value,val,Complex.ofReal_pow,pow_mul]

theorem obs_occ (W : ℝ → Ω → Space d) (s : ℝ) (t : Test) (a : Mode) (ω : Ω) :
    (obs e W s).occ t a ω = ∫ u in Icc (0:ℝ) s, value e t a (W u ω) := by
  rw [Data.occ_time]
  simp_rw [obs_endpoint]

variable [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → Space d}

theorem occ_meas (h : Measurable (Function.uncurry W)) (t : Test) (a : Mode) :
    Measurable (fun x : ℝ × Ω => (obs e W x.1).occ t a x.2) := by
  let f (z : (ℝ × Ω) × ℝ) :=
    if 0 ≤ z.2 ∧ z.2 ≤ z.1.1 then value e t a (W z.2 z.1.2) else 0
  have hf : Measurable f := by
    refine Measurable.ite ?_ ((value_meas e t a).comp (h.comp
      (measurable_snd.prodMk measurable_fst.snd))) measurable_const
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have he (x : ℝ × Ω) :
      (obs e W x.1).occ t a x.2 = ∫ s, f (x,s) := by
    rw [obs_occ,←integral_indicator measurableSet_Icc]
    simp [f, Set.indicator]
  simp_rw [he]
  exact (hf.stronglyMeasurable.integral_prod_right').measurable

theorem prod_meas (h : Measurable (Function.uncurry W)) (I : List Factor) :
    Measurable (fun x : ℝ × Ω => Jet.prod (obs e W x.1) I x.2) := by
  induction I with
  | nil => exact measurable_const
  | cons i I ih =>
    simp only [Jet.prod,List.map_cons,List.prod_cons]
    exact (occ_meas e h i.1 i.2).mul ih

theorem raw_meas (h : Measurable (Function.uncurry W)) (t : Test) (a : Mode) (I : List Factor) :
    Measurable (fun x : ℝ × Ω => (obs e W x.1).raw t a I x.2) := by
  simp only [Data.raw,obs_endpoint]
  exact ((value_meas e t a).comp h).mul (prod_meas e h I)

def sample (t : ℝ) (p : ℝ → Space d) : Space d :=
  limUnder atTop (fun n : ℕ => p ((⌊t * (n:ℝ)⌋₊:ℝ) / n))

theorem sample_meas : Measurable (Function.uncurry (sample (d := d))) := by
  let f (n : ℕ) (x : ℝ × (ℝ → Space d)) := x.2 ((⌊x.1 * (n:ℝ)⌋₊:ℝ) / n)
  have hf (n : ℕ) : StronglyMeasurable (f n) := by
    have hg : Measurable (fun x : ℕ × (ℝ → Space d) => x.2 ((x.1:ℝ)/n)) :=
      measurable_from_prod_countable_right
        (fun k => measurable_pi_apply (X := fun _ : ℝ => Space d) ((k:ℝ)/n))
    exact (hg.comp ((measurable_fst.mul measurable_const).nat_floor.prodMk
      measurable_snd)).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l:=atTop) hf).measurable

theorem sample_eq {p : ℝ → Space d} (hp : Continuous p) {s : ℝ} (hs : 0 ≤ s) :
    sample s p = p s := by
  exact (hp.continuousAt.tendsto.comp
    ((tendsto_nat_floor_mul_div_atTop hs).comp tendsto_natCast_atTop_atTop)).limUnder_eq

private theorem fixFirst {f : ℝ → Ω → ℂ} (h : Measurable (Function.uncurry f)) (s : ℝ) :
    Measurable (f s) := h.comp (measurable_const.prodMk measurable_id)

theorem sample_raw_meas (s : ℝ) (t : Test) (a : Mode) (I : List Factor) :
    Measurable ((obs e sample s).raw t a I) :=
  fixFirst (f := fun u => (obs e sample u).raw t a I) (raw_meas e sample_meas t a I) s

theorem Brownian.raw_stopped (h : Brownian μ W) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (t : Test) (a : Mode) (I : List Factor) :
    (obs e sample s).raw t a I ∘ stopped W s =ᵐ[μ] (obs e W s).raw t a I := by
  filter_upwards [h.stopped_continuous hs.2] with ω c
  have u (i : Factor) : (obs e sample s).occ i.1 i.2 (stopped W s ω) =
      (obs e W s).occ i.1 i.2 ω := by
    rw [obs_occ,obs_occ]
    refine setIntegral_congr_fun measurableSet_Icc (fun y hy => ?_)
    rw [sample_eq c hy.1,stopped_eval hy ω]
  simp only [Function.comp_apply,Data.raw,obs_endpoint,Jet.prod,u,sample_eq c hs.1,
    stopped_eval (s:=s) ⟨hs.1,le_rfl⟩]

#print axioms Brownian.raw_stopped
end KiwiLean.S0005.Axis.Polar
