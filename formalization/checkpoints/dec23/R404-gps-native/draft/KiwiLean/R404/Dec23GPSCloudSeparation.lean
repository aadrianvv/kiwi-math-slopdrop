import KiwiLean.R404.Dec23GPSPoissonVoid
import Mathlib.Probability.Independence.InfinitePi

/-! The *actual* finite Poisson sampler avoids spatial collisions under
a diffuse spatial projection, including the zero measure (whose auxiliary
normalized sampling stream can be atomic, but whose actual list is empty).
No injectivity of the observations of the mutually independent uniforms is
assumed. This applies to the pooled two-sign clock as one list. -/
noncomputable section
open Real Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
namespace KiwiLean.R404.GPSPoisson
variable {Z Y:Type*} [MeasurableSpace Z] [Nonempty Z] [MeasurableSpace Y] [MeasurableEq Y]

theorem cloud_avoids_null (m:FiniteMeasure Z) (A:Set Z) (ma:MeasurableSet A) (nil:(m:Measure Z) A=0):
    ∀ᵐ c ∂actualCloud m,∀j<c.1,c.2 j∉A :=by
  have mass:(m:Measure Z).real A=0:=(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr nil
  have H:=actual_void m A ma
  rw [mass,neg_zero,Real.exp_zero] at H
  exact (mem_ae_iff_prob_eq_one (measurable_avoids A ma)).mpr
    ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp (H.trans ENNReal.toReal_one.symm))

theorem projected_simple (m:FiniteMeasure Z) (f:Z→Y) (mf:Measurable f)
    (diffuse:∀y,(m:Measure Z) (f ⁻¹' {y})=0):
    ∀ᵐ c ∂actualCloud m,∀i<c.1,∀j<c.1,i≠j→f (c.2 i)≠f (c.2 j) :=by
  by_cases zero:m=0
  · subst m
    filter_upwards [cloud_avoids_null (0:FiniteMeasure Z) univ MeasurableSet.univ (by simp)] with c h i hi
    exact (h i hi (mem_univ _)).elim
  · let baseLaw:Measure Z:=m.normalize
    let V:=Measure.infinitePi (fun _:ℕ=>baseLaw)
    let : IsProbabilityMeasure baseLaw:=by dsimp only [baseLaw];infer_instance
    let : IsProbabilityMeasure V:=by dsimp only [V];infer_instance
    have nf (y:Y):baseLaw (f ⁻¹' {y})=0:=by
      change (m.normalize:Measure Z) (f ⁻¹' {y})=0
      rw [m.toMeasure_normalize_eq_of_nonzero zero,Measure.smul_apply,diffuse y,smul_zero]
    have two:∀ᵐ p ∂baseLaw.prod baseLaw,f p.1≠f p.2:=by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (mf.comp measurable_fst) (mf.comp measurable_snd)).compl).mpr
      apply Eventually.of_forall;intro x
      rw [ae_iff];convert nf (f x) using 2;ext z;simp [eq_comm]
    have pa (i j:ℕ) (ne:i≠j) : ∀ᵐ s ∂V,f (s i)≠f (s j):=by
      have mp:MeasurePreserving (fun s:ℕ→Z=>(s i,s j)) V (baseLaw.prod baseLaw):=
        ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),Measure.infinitePi_map_eval_prod ne⟩
      exact mp.quasiMeasurePreserving.tendsto_ae.eventually two
    have whole:∀ᵐ s ∂V,∀i j:ℕ,i≠j→f (s i)≠f (s j):=by
      apply ae_all_iff.mpr;intro i;apply ae_all_iff.mpr;intro j
      by_cases ne:i=j
      · exact Eventually.of_forall (fun _ bad=>(bad ne).elim)
      · filter_upwards [pa i j ne] with s h _;exact h
    have ident:MeasurePreserving (Prod.snd:Cloud Z→ℕ→Z) (actualCloud m) V:=
      measurePreserving_snd
    filter_upwards [ident.quasiMeasurePreserving.tendsto_ae.eventually whole] with c h i _ j _ ij
    exact h i j ij

#print axioms projected_simple
end KiwiLean.R404.GPSPoisson
