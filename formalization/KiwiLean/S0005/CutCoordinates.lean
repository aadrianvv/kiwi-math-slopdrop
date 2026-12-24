import KiwiLean.S0005.CutSegments

/-! S0005. Exchanging imaginary coordinates of two independent planar
Brownian motions preserves the planar law. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

private theorem shuffle {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Measure X) (N : Measure Y) [IsProbabilityMeasure M] [IsProbabilityMeasure N] :
    MeasurePreserving (fun p : (X × Y) × X × Y => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((M.prod N).prod (M.prod N)) ((M.prod M).prod (N.prod N)) := by
  have H := (measurePreserving_prodAssoc M N N).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id N)).comp
      (measurePreserving_prodAssoc N M N).symm)
  exact (measurePreserving_prodAssoc M M (N.prod N)).symm.comp
    (((MeasurePreserving.id M).prod H).comp (measurePreserving_prodAssoc M N (M.prod N)))

private theorem split_indep {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → X} {D : Ω → Y}
    (mP : Measurable P) (mD : Measurable D) (i : IndepFun P D μ) :
    IndepFun (fun ω : Ω × Ω => (P ω.1,P ω.2)) (fun ω => (D ω.1,D ω.2)) (μ.prod μ) := by
  let M := μ.map P
  let N := μ.map D
  let : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff mD.aemeasurable).mpr inferInstance
  have p : MeasurePreserving P μ M := ⟨mP,rfl⟩
  have q : MeasurePreserving D μ N := ⟨mD,rfl⟩
  have u : MeasurePreserving (fun ω => (P ω,D ω)) μ (M.prod N) :=
    ⟨mP.prodMk mD,i.map_prod_eq_prod_map_map mP.aemeasurable mD.aemeasurable⟩
  refine (indepFun_iff_map_prod_eq_prod_map_map (mP.comp measurable_fst |>.prodMk
    (mP.comp measurable_snd) |>.aemeasurable) (mD.comp measurable_fst |>.prodMk
    (mD.comp measurable_snd) |>.aemeasurable)).mpr ?_
  exact ((shuffle M N).comp (u.prod u)).map_eq.trans
    (congrArg₂ Measure.prod (p.prod p).map_eq (q.prod q).map_eq).symm

def mix (p : ℂ × ℂ) : ℂ := p.1.re + (p.2.im:ℂ)*Complex.I

@[fun_prop] theorem mix_meas : Measurable mix := by unfold mix; fun_prop

@[simp] theorem mix_re (p : ℂ × ℂ) : (mix p).re = p.1.re := by simp [mix]
@[simp] theorem mix_im (p : ℂ × ℂ) : (mix p).im = p.2.im := by simp [mix]

private theorem mixed_law (s : ℝ) :
    MeasurePreserving mix ((planeNormal s).prod (planeNormal s)) (planeNormal s) := by
  have p : MeasurePreserving (planeStep s) normalPair (planeNormal s) := ⟨planeStep_meas _,rfl⟩
  have q : MeasurePreserving (fun x : (ℝ × ℝ) × ℝ × ℝ => (x.1.1,x.2.2))
      (normalPair.prod normalPair) normalPair :=
    (measurePreserving_fst (μ:=gaussianReal 0 1) (ν:=gaussianReal 0 1)).prod
      measurePreserving_snd
  have e : mix ∘ Prod.map (planeStep s) (planeStep s) = planeStep s ∘
      (fun x : (ℝ × ℝ) × ℝ × ℝ => (x.1.1,x.2.2)) := by
    funext x
    apply Complex.ext <;> simp [planeStep]
  refine ⟨mix_meas,?_⟩
  rw [←(p.prod p).map_eq,Measure.map_map mix_meas (p.prod p).measurable,e]
  exact (p.comp q).map_eq

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def mixed (W : ℝ → Ω → ℂ) (t : ℝ) (p : Ω × Ω) := mix (W t p.1,W t p.2)

theorem mixed_brownian (h : Brownian μ W) : Brownian (μ.prod μ) (mixed W) := by
  have ed (s t : ℝ) : mixed W t - mixed W s =
      mix ∘ (fun p : Ω × Ω => ((W t - W s) p.1,(W t - W s) p.2)) := by
    funext p
    apply Complex.ext <;> simp [mixed]
  constructor
  · exact mix_meas.comp ((h.measurable.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (h.measurable.comp (measurable_fst.prodMk measurable_snd.snd)))
  · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h.continuous,
      measurePreserving_snd.quasiMeasurePreserving.ae h.continuous] with p hp hq
    exact (show Continuous mix by unfold mix; fun_prop).comp_continuousOn (hp.prodMk hq)
  · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h.start,
      measurePreserving_snd.quasiMeasurePreserving.ae h.start] with p hp hq
    simp [mixed,mix,hp,hq]
  · intro s t hs hst ht
    let f (z : (ℝ → ℂ) × (ℝ → ℂ)) (r : ℝ) := mix (z.1 r,z.2 r)
    have m : Measurable f := by unfold f; fun_prop
    rw [ed]
    exact (split_indep (h.history_meas s) ((h.at_meas t).sub (h.at_meas s))
      (h.indep hs hst ht)).comp m mix_meas
  · intro s t hs hst ht
    rw [ed]
    have w : MeasurePreserving (W t - W s) μ (planeNormal (t-s)) :=
      ⟨(h.at_meas t).sub (h.at_meas s),(h.increment hs hst ht).map_eq⟩
    exact ⟨((mixed_law _).comp (w.prod w)).measurable.aemeasurable,
      ((mixed_law _).comp (w.prod w)).map_eq⟩

#print axioms mixed_brownian
end KiwiLean.S0005.Cut
