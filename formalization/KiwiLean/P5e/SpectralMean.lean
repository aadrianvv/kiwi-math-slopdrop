import KiwiLean.P5e.SpectralSeed

/-! Exact mean and submean identities for the seed, via narrow restart
at a centered sphere. No differentiability or boundary regularity input. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory ProbabilityTheory Filter Set Metric KiwiLean.P5d RestartD
open scoped ENNReal NNReal Topology Classical
noncomputable section

variable {d : ℕ} [Nonempty (Fin d)] {K : Set (Euclid d)} {r : ℝ} {z : Euclid d}

theorem reset_law (hr : 0 < r) :
    (brown d).map (fun x ↦ (dir r x,fresh (radius d r) x)) =
      (angle (Euclid d)).prod (brown d) := by
  have ht := radius_stop d r
  have hh := dir_legal (d := d) r
  have hB := wiener_spec (1 : Matrix (Fin d) (Fin d) ℝ)
  have he := legal_fresh hB ht (finite hr) hh
  have hy : (brown d).map (fresh (radius d r)) = brown d :=
    (fresh_preserves hB ht (finite hr)).map_eq
  rw [he.map_prod_eq_prod_map_map hh.1.aemeasurable (fresh_meas ht).aemeasurable,
    dir_law hr,hy]

def again (K : Set (Euclid d)) (z : Euclid d) (r : ℝ) :=
  {x : Path d | wins K (land z r (dir r x)) (fresh (radius d r) x)}

private theorem recover {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Y} {g : X → X} {A : Set (Y × X)}
    (hm : MeasurableSet A) (hf : Measurable f) (hg : Measurable g)
    (hl : μ.map (fun x ↦ (f x,g x)) = ν.prod μ) :
    μ.real ((fun x ↦ (f x,g x)) ⁻¹' A) =
      ∫ y, μ.real (Prod.mk y ⁻¹' A) ∂ν := by
  rw [measureReal_def,← Measure.map_apply (hf.prodMk hg) hm,hl,Measure.prod_apply hm]
  exact (integral_toReal (μ := ν)
    (measurable_measure_prodMk_left (ν := μ) hm).aemeasurable
    (Eventually.of_forall fun _ ↦ measure_lt_top _ _)).symm

private theorem recover_event {X Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Y} {g : X → X} (p : Z → X → Prop) (s : Y → Z)
    (hp : MeasurableSet {q : Z × X | p q.1 q.2}) (hs : Measurable s)
    (hf : Measurable f) (hg : Measurable g)
    (hl : μ.map (fun x ↦ (f x,g x)) = ν.prod μ) :
    μ.real {x | p (s (f x)) (g x)} = ∫ y, μ.real {x | p (s y) x} ∂ν :=
  recover (hp.preimage ((hs.comp measurable_fst).prodMk measurable_snd)) hf hg hl

theorem seed_integral (hk : IsClosed K) (hr : 0 < r) (z : Euclid d) :
    (brown d).real (again K z r) =
      ∫ u, seed K (land z r u) ∂angle (Euclid d) := by
  unfold again seed
  exact recover_event (μ := brown d) (ν := angle (Euclid d)) (wins K) (land z r)
    (wins_open hk).measurableSet (by unfold land; fun_prop)
    (dir_legal (d := d) r).1 (fresh_meas (radius_stop d r)) (reset_law hr)

theorem seed_submean (hk : IsClosed K) (hr : 0 < r)
    (hz : closedBall z r ⊆ closedBall (0 : Euclid d) 2) :
    seed K z ≤ ∫ u, seed K (land z r u) ∂angle (Euclid d) := by
  rw [← seed_integral hk hr]
  refine ENNReal.toReal_mono (measure_ne_top (brown d) _) (measure_mono_ae ?_)
  filter_upwards [starts (standard d),finite hr] with x hx ht
  exact before_after hr hx ht hz

theorem seed_mean (hk : IsClosed K) (hr : 0 < r)
    (hz : closedBall z r ⊆ closedBall (0 : Euclid d) 2) (he : closedBall z r ⊆ Kᶜ) :
    seed K z = ∫ u, seed K (land z r u) ∂angle (Euclid d) := by
  refine le_antisymm (seed_submean hk hr hz) ?_
  rw [← seed_integral hk hr]
  refine ENNReal.toReal_mono (measure_ne_top (brown d) _) (measure_mono_ae ?_)
  filter_upwards [starts (standard d),finite hr] with x hx ht
  exact after_before hr hx ht he

#print axioms seed_submean
#print axioms seed_mean
end
end KiwiLean.P5e.Cone.Caps
