import KiwiLean.R405.GeneralPointedGerms

/-! # R405: Hausdorff separation for the lifted branch neighborhoods

Distinct singular branches can accumulate globally without compromising Hausdorffness
of the quotient by pointed germs. We prove separation for the genuine (unpunctured)
families of nearby pointed germs, even when both branches hit the same ambient point. -/

namespace KiwiLean.R405
open Set Filter Topology

theorem imageRead_eq_forces_value {X W Y : Type*} [TopologicalSpace X] [TopologicalSpace W]
    [TopologicalSpace Y] [T2Space Y] {P : X → Y} {Q : W → Y} {x : X} {y : W}
    (hP : ContinuousAt P x) (hQ : ContinuousAt Q y) (he : imageRead P x=imageRead Q y) :
    P x=Q y := by
  apply tendsto_nhds_unique hP.tendsto
  change imageRead P x ≤ _
  rw [he]; exact hQ.tendsto

theorem germFamily_disjoint_of_local {X W Y : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {P : X → Y} {Q : W → Y} {x : X} {y : W} {U : Set X} {V : Set W}
    (hU : U ∈ 𝓝 x) (hV : V ∈ 𝓝 y)
    (h : ∀ z ∈ U, ∀ w ∈ V, imageRead P z ≠ imageRead Q w) :
    Disjoint (germFamily P x) (germFamily Q y) := by
  apply Filter.disjoint_of_disjoint_of_mem _ (Filter.image_mem_map hU) (Filter.image_mem_map hV)
  rw [Set.disjoint_left]
  rintro a ⟨z,hz,rfl⟩ ⟨w,hw,heq⟩
  exact h z hz w hw heq.symm

/-- Distinct actual values may be separated before doing any singularity theory. -/
theorem germFamily_disjoint_of_values {X W Y : Type*} [TopologicalSpace X] [TopologicalSpace W]
    [TopologicalSpace Y] [T2Space Y] {P : X → Y} {Q : W → Y} {x : X} {y : W}
    (hp : ∀ᶠ z in 𝓝 x, ContinuousAt P z) (hq : ∀ᶠ w in 𝓝 y, ContinuousAt Q w)
    (hne : P x ≠ Q y) : Disjoint (germFamily P x) (germFamily Q y) := by
  obtain ⟨U,V,hU,hV,hx,hy,hdis⟩ := t2_separation hne
  have H := hp.and (hp.self_of_nhds.tendsto (hU.mem_nhds hx))
  have J := hq.and (hq.self_of_nhds.tendsto (hV.mem_nhds hy))
  apply germFamily_disjoint_of_local H J
  rintro z ⟨hz,hu⟩ w ⟨hw,hv⟩ he
  exact Set.disjoint_left.mp hdis hu ((imageRead_eq_forces_value hz hw he).symm ▸ hv)

theorem primitive_germFamilies_disjoint {a b : ℕ} (ha : 0<a) (hb : 0<b)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (hi : InjOn (fun z : ℂ => (z^a,f z)) (Metric.ball 0 r))
    (hj : InjOn (fun z : ℂ => (z^b,g z)) (Metric.ball 0 s))
    (hne : traceGerm a f ≠ traceGerm b g) :
    Disjoint (germFamily (fun z : ℂ => (z^a,f z)) 0)
      (germFamily (fun z : ℂ => (z^b,g z)) 0) := by
  rcases primitive_chart_transition_or_separation ha hb hf hg hr hs hi hj with he | hsep
  · exact False.elim (hne ((traceGerm_eq_iff ha hb hf hg hr hs hi hj).mpr he))
  · obtain ⟨d,hd,H⟩ := hsep
    have H' : ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖<d ∧ ContinuousAt f z := by
      have hB : ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖<d := by
        filter_upwards [Metric.ball_mem_nhds (0:ℂ) hd] with z hz
        simpa [Metric.mem_ball] using hz
      exact hB.and (hf.eventually_analyticAt.mono fun _ hz => hz.continuousAt)
    have J : ∀ᶠ w in 𝓝 (0:ℂ), ContinuousAt g w := hg.eventually_analyticAt.mono fun _ hz => hz.continuousAt
    apply germFamily_disjoint_of_local H' J
    rintro z ⟨hz,hf'⟩ w hg' he
    have hz' : ContinuousAt (fun z : ℂ => (z^a,f z)) z := (by fun_prop : ContinuousAt (fun t:ℂ => t^a) z).prodMk hf'
    have hw' : ContinuousAt (fun w : ℂ => (w^b,g w)) w := (by fun_prop : ContinuousAt (fun t:ℂ => t^b) w).prodMk hg'
    have heq := imageRead_eq_forces_value hz' hw' he
    obtain ⟨rfl,rfl⟩ := H z w hz (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    exact hne he

/-- Full singular-branch disjointness for arbitrary analytic pairs centered at zero,
with arbitrary second coordinates. Neither input parametrization must be primitive. -/
theorem different_trace_germFamily_disjoint {f g F G : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0=0) (hfn : ¬(∀ᶠ z in 𝓝 0, f z=0))
    (hg : AnalyticAt ℂ g 0) (hF : AnalyticAt ℂ F 0) (hF0 : F 0=0)
    (hFn : ¬(∀ᶠ z in 𝓝 0, F z=0)) (hG : AnalyticAt ℂ G 0)
    (hne : imageRead (fun z => (f z,g z)) 0 ≠ imageRead (fun z => (F z,G z)) 0) :
    Disjoint (germFamily (fun z => (f z,g z)) 0) (germFamily (fun z => (F z,G z)) 0) := by
  obtain ⟨a,p,ha,hp,⟨r,hr,hi⟩,hp1,hp2⟩ := analytic_pair_two_reads hf hf0 hfn hg
  obtain ⟨b,q,hb,hq,⟨s,hs,hj⟩,hq1,hq2⟩ := analytic_pair_two_reads hF hF0 hFn hG
  rw [hp2,hq2]
  exact primitive_germFamilies_disjoint ha hb hp hq hr hs hi hj
    (fun h => hne (hp1.trans (h.trans hq1.symm)))

#print axioms different_trace_germFamily_disjoint
end KiwiLean.R405
