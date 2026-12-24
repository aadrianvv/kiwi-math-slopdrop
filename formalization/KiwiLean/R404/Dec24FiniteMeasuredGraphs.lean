import KiwiLean.R404.Dec23GPSUnmarkedGraphJoin

/-! A marginal GPS theorem for *one* annulus at a time suffices for a
finite stencil, provided the limiting observation is a measurable function
of the same critical state. The original measurements may be arbitrarily
dependent. No finite-family GPS convergence or coupling is assumed. -/

noncomputable section
namespace KiwiLean.R404.GPSUnmarked
open Set Filter MeasureTheory
open scoped ENNReal Topology Classical

private theorem finite_join_map_map {U V W : Type*}
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    (p : ProbabilityMeasure U) (f : U → V) (g : V → W)
    (mf : Measurable f) (mg : Measurable g) :
    (p.map f).map g = p.map (fun u => g (f u)) := by
  apply Subtype.ext
  exact Measure.map_map mg mf

/-- Adding finitely many observations, one coordinate graph at a time.
The `state` input is useful also when the family is empty. The `fallback`
is used only to fill coordinates during the proof and does not occur
in the limit or in any convergence premise. -/
theorem finite_measurable_graph_join {X Y ι I : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompleteSpace Y] [Fintype ι]
    {l : Filter I} [l.IsCountablyGenerated]
    (P : I → ProbabilityMeasure (X × (ι → Y))) (μ : ProbabilityMeasure X)
    (F : X → ι → Y) (mf : ∀ i, Measurable (fun x => F x i)) (fallback : Y)
    (state : Tendsto (fun n => (P n).map Prod.fst) l (𝓝 μ))
    (each : ∀ i, Tendsto (fun n => (P n).map (fun z => (z.1, z.2 i))) l
      (𝓝 (μ.map (fun x => (x,F x i))))) :
    Tendsto P l (𝓝 (μ.map (fun x => (x,F x)))) := by
  classical
  let mask (s : Finset ι) (z : X × (ι → Y)) : X × (ι → Y) :=
    (z.1,fun j => if j ∈ s then z.2 j else fallback)
  have cm (s) : Continuous (mask s) := by
    apply continuous_fst.prodMk
    apply continuous_pi
    intro j
    by_cases h : j ∈ s
    · simp only [ite_eq_left h]; fun_prop
    · simp only [ite_eq_right h]; exact continuous_const
  let full := fun x => (x,F x)
  have mfull : Measurable full := measurable_id.prodMk (Measurable.of_eval mf)
  let target s := μ.map (fun x => mask s (full x))
  have hs : ∀ s : Finset ι, Tendsto (fun n => (P n).map (mask s)) l (𝓝 (target s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let zero := fun x : X => (x,fun _ : ι => fallback)
      have cz : Continuous zero := continuous_id.prodMk continuous_const
      have q := ((ProbabilityMeasure.continuous_map cz).tendsto μ).comp state
      have hmask : ∀ z, zero z.1 = mask ∅ z := by intro z; simp [zero,mask]
      have htarget : μ.map zero = target ∅ := congrArg (fun f => μ.map f) (funext (fun x => hmask (full x)))
      rw [←htarget]
      refine q.congr (fun n => ?_)
      exact (finite_join_map_map (P n) Prod.fst zero measurable_fst cz.measurable).trans
        (congrArg (fun f => (P n).map f) (funext hmask))
    | @insert i s _ ih =>
      let split := fun z : X × (ι → Y) => (mask s z,z.2 i)
      have csplit : Continuous split := (cm s).prodMk ((continuous_apply i).comp continuous_snd)
      let partials := fun n => (P n).map split
      let ti := fun x : X => F x i
      have first : Tendsto (fun n => (partials n).map Prod.fst) l (𝓝 (target s)) := by
        apply ih.congr
        intro n
        exact (finite_join_map_map (P n) split Prod.fst csplit.measurable measurable_fst).symm
      let pick := fun z : (X × (ι → Y)) × Y => (z.1.1,z.2)
      have cpick : Continuous pick := (continuous_fst.comp continuous_fst).prodMk continuous_snd
      let graph := fun z : X × (ι → Y) => (z.1,ti z.1)
      have mg : Measurable graph := measurable_fst.prodMk ((mf i).comp measurable_fst)
      have htarget : (target s).map graph = μ.map (fun x => (x,ti x)) :=
        finite_join_map_map μ (fun x => mask s (full x)) graph ((cm s).measurable.comp mfull) mg
      have pickConv : Tendsto (fun n => (partials n).map pick) l (𝓝 ((target s).map graph)) := by
        rw [htarget]
        apply (each i).congr
        intro n
        exact (finite_join_map_map (P n) split pick csplit.measurable cpick.measurable).symm
      have cj := unmarked_graph_join partials (target s) Prod.fst continuous_fst ti (mf i) first pickConv
      let merge := fun z : (X × (ι → Y)) × Y => (z.1.1,fun j => if j=i then z.2 else z.1.2 j)
      have cmg : Continuous merge := by
        apply (continuous_fst.comp continuous_fst).prodMk
        apply continuous_pi
        intro j
        by_cases eq : j = i
        · simp only [ite_eq_left eq]; exact continuous_snd
        · simp only [ite_eq_right eq]; fun_prop
      have hm (z : X × (ι → Y)) : merge (split z) = mask (insert i s) z := by
        refine Prod.ext ?_ ?_
        · rfl
        funext j
        by_cases e : j=i
        · subst j; simp [merge,split,mask]
        · simp [merge,split,mask,e]
      let augment := fun z : X × (ι → Y) => (z,ti z.1)
      have ma : Measurable augment := measurable_id.prodMk ((mf i).comp measurable_fst)
      have limit : ((target s).map augment).map merge = target (insert i s) := by
        rw [finite_join_map_map (target s) augment merge ma cmg.measurable]
        change (μ.map (fun x => mask s (full x))).map _ = _
        exact (finite_join_map_map μ (fun x => mask s (full x)) (fun z => merge (augment z))
          ((cm s).measurable.comp mfull) (cmg.measurable.comp ma)).trans
          (congrArg (fun f => μ.map f) (funext (fun x => hm (full x))))
      rw [←limit]
      have done := ((ProbabilityMeasure.continuous_map cmg).tendsto _).comp cj
      refine done.congr (fun n => ?_)
      exact (finite_join_map_map (P n) split merge csplit.measurable cmg.measurable).trans
        (congrArg (fun f => (P n).map f) (funext hm))
  have all := hs Finset.univ
  have eqmask : mask Finset.univ = id := by funext z; simp [mask]
  have targ : target Finset.univ = μ.map full := by simp [target,eqmask]
  rw [targ] at all
  apply all.congr
  intro n
  rw [eqmask]
  apply Subtype.ext
  exact Measure.map_id

#print axioms finite_measurable_graph_join
end KiwiLean.R404.GPSUnmarked
end
