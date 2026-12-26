import KiwiLean.R405.PrimitiveTransitions
import KiwiLean.R405.AnalyticPairNormalization

/-! # R405: genuine pointed trace germs and their singular charts

A pointed branch is represented by its filter of parameter-disk images in the
ambient bidisk. This does not impose that the global union of all branches be
closed. Any actual analytic pair with nonconstant first germ has the same image
filter as its primitive chart. Distinct primitive charts over a common image point
have disjoint punctured traces. -/

namespace KiwiLean.R405
open Set Filter Topology

/-- The actual neighborhood-image filter of a centered monomial chart. -/
noncomputable def traceGerm (k : ℕ) (f : ℂ → ℂ) : Filter (ℂ × ℂ) :=
  Filter.map (fun z : ℂ => (z^k,f z)) (𝓝 0)

/-- If two primitive monomial charts determine the same pointed analytic curve germ,
in the sense of equality of their image filters, their true coordinate change is
multiplication by a single root of unity. The converse is also exact. -/
theorem traceGerm_eq_iff {a b : ℕ} (ha : 0<a) (hb : 0<b)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (hi : InjOn (fun z : ℂ => (z^a,f z)) (Metric.ball 0 r))
    (hj : InjOn (fun z : ℂ => (z^b,g z)) (Metric.ball 0 s)) :
    traceGerm a f = traceGerm b g ↔
      a=b ∧ ∃ ζ : ℂ, ζ^a=1 ∧ f =ᶠ[𝓝 0] fun z => g (ζ*z) := by
  constructor
  · intro He
    rcases primitive_chart_transition_or_separation ha hb hf hg hr hs hi hj with ht | hsep
    · exact ht
    · obtain ⟨d,hd,H⟩ := hsep
      have hrange : range (fun y : ℂ => (y^b,g y)) ∈ traceGerm a f := He ▸ range_mem_map
      change ∀ᶠ x in 𝓝 (0:ℂ), ∃ y : ℂ, (y^b,g y)=(x^a,f x) at hrange
      have hB : ∀ᶠ x in 𝓝 (0:ℂ), ‖x‖<d := by
        filter_upwards [Metric.ball_mem_nhds (0:ℂ) hd] with z hz
        simpa [Metric.mem_ball] using hz
      have hh : ∀ᶠ x in 𝓝 (0:ℂ), x=0 := by
        filter_upwards [hrange,hB] with x ⟨y,hy⟩ hx
        exact (H x y hx (congrArg Prod.fst hy.symm) (congrArg Prod.snd hy.symm)).1
      have hn : ∀ᶠ x in 𝓝[≠] (0:ℂ), x≠0 := self_mem_nhdsWithin
      obtain ⟨x,hx,hx'⟩ := (hn.and (hh.filter_mono nhdsWithin_le_nhds)).exists
      exact False.elim (hx hx')
  · rintro ⟨rfl,ζ,hζ,H⟩
    have hz : ζ ≠ 0 := by rintro rfl; simp [zero_pow ha.ne'] at hζ
    calc
      traceGerm a f = Filter.map ((fun z : ℂ => (z^a,g z)) ∘ (ζ*·)) (𝓝 0) := by
        apply Filter.map_congr
        filter_upwards [H] with x hx
        exact Prod.ext (by simp [mul_pow,hζ]) hx
      _ = traceGerm a g := by rw [← Filter.map_map, map_mul_left_nhds₀ hz, mul_zero]; rfl

/-- Distinct actual pointed trace germs have disjoint ambient punctured branches.
In fact the first punctured branch already misses the *unpunctured* second trace. -/
theorem distinct_traceGerm_disjoint {a b : ℕ} (ha : 0<a) (hb : 0<b)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (hi : InjOn (fun z : ℂ => (z^a,f z)) (Metric.ball 0 r))
    (hj : InjOn (fun z : ℂ => (z^b,g z)) (Metric.ball 0 s))
    (hne : traceGerm a f ≠ traceGerm b g) :
    Disjoint (Filter.map (fun z : ℂ => (z^a,f z)) (𝓝[≠] 0)) (traceGerm b g) := by
  rcases primitive_chart_transition_or_separation ha hb hf hg hr hs hi hj with he | hsep
  · exact False.elim (hne ((traceGerm_eq_iff ha hb hf hg hr hs hi hj).mpr he))
  · obtain ⟨d,hd,H⟩ := hsep
    let A := {z : ℂ | z ≠ 0 ∧ ‖z‖<d}
    have hA : A ∈ 𝓝[≠] (0:ℂ) := by
      have hn : ∀ᶠ x in 𝓝[≠] (0:ℂ), x≠0 := self_mem_nhdsWithin
      have hB : ∀ᶠ x in 𝓝 (0:ℂ), ‖x‖<d := by
        filter_upwards [Metric.ball_mem_nhds (0:ℂ) hd] with z hz
        simpa [Metric.mem_ball] using hz
      exact hn.and (hB.filter_mono nhdsWithin_le_nhds)
    apply Filter.disjoint_of_disjoint_of_mem _ (Filter.image_mem_map hA) Filter.range_mem_map
    rw [Set.disjoint_left]
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy⟩
    exact hx.1 (H x y hx.2 (congrArg Prod.fst hy.symm) (congrArg Prod.snd hy.symm)).1

/-- Even a multiply-covered singular chart determines exactly its primitive trace
filter, not only a common ambient tangent or common value. -/
theorem actual_pair_trace_primitive {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf0 : f 0=0) (hne : ¬(∀ᶠ z in 𝓝 0, f z=0)) (hg : AnalyticAt ℂ g 0) :
    ∃ (l : ℕ) (G : ℂ → ℂ), 0<l ∧ AnalyticAt ℂ G 0 ∧
      Filter.map (fun z : ℂ => (f z,g z)) (𝓝 0) = traceGerm l G ∧
      ∃ r : ℝ, 0<r ∧ InjOn (fun s : ℂ => (s^l,G s)) (Metric.ball 0 r) := by
  obtain ⟨b,l,u,_,G,hb,hl,hu,_,hu0,_,hud,_,_,hG,hpair,hinj⟩ :=
    normalize_analytic_pair hf hf0 hne hg
  refine ⟨l,G,hl,hG,?_,hinj⟩
  have H : Filter.map u (𝓝 0) = 𝓝 0 := by simpa only [hu0] using hu.hasStrictDerivAt.map_nhds_eq hud
  calc
    _ = Filter.map ((fun s : ℂ => (s^l,G s)) ∘ (fun z : ℂ => z^b) ∘ u) (𝓝 0) :=
      Filter.map_congr hpair
    _ = _ := by rw [← Filter.map_map,← Filter.map_map,H,power_nhds_zero hb]; rfl

#print axioms traceGerm_eq_iff
#print axioms distinct_traceGerm_disjoint
#print axioms actual_pair_trace_primitive
end KiwiLean.R405
