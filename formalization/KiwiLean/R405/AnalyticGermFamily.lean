import KiwiLean.R405.PointedTraceGerms

/-! # R405: lifting images to images of pointed germs

Equality of image germs need not determine neighborhoods in a quotient of arbitrary
maps. For the actual analytic parametrizations it does: the primitive normalized
power chart is a locally open parameter map, also at all its branch points. -/

namespace KiwiLean.R405
open Set Filter Topology

/-- Genuine image germ and its once-lifted family of pointed image germs; the latter
is a filter on the set of germs and does not require an ambient topology on that set. -/
def imageRead {X Y : Type*} [TopologicalSpace X] (F : X → Y) (x : X) : Filter Y :=
  Filter.map F (𝓝 x)

def germFamily {X Y : Type*} [TopologicalSpace X] (F : X → Y) (x : X) : Filter (Filter Y) :=
  imageRead (imageRead F) x

theorem germFamily_factor {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Z} {R : Y → Z} {d : X → Y} {x : X}
    (h : F =ᶠ[𝓝 x] R ∘ d)
    (ho : ∀ᶠ z in 𝓝 x, Filter.map d (𝓝 z) = 𝓝 (d z)) :
    germFamily F x = germFamily R (d x) := by
  have H : imageRead F =ᶠ[𝓝 x] (imageRead R) ∘ d := by
    filter_upwards [h.eventuallyEq_nhds,ho] with z hz hdz
    change Filter.map F (𝓝 z) = Filter.map R (𝓝 (d z))
    rw [Filter.map_congr hz,← Filter.map_map,hdz]
  unfold germFamily imageRead at *
  rw [Filter.map_congr H,← Filter.map_map,ho.self_of_nhds]

/-- Every positive complex power is locally open at every point: at zero by
surjectivity on balls; away from zero by its actual nonvanishing analytic derivative. -/
theorem power_nhds_everywhere {b : ℕ} (hb : 0<b) (z : ℂ) :
    Filter.map (fun x : ℂ => x^b) (𝓝 z) = 𝓝 (z^b) := by
  by_cases hz : z=0
  · subst z; simpa [zero_pow hb.ne'] using power_nhds_zero hb
  · have H : deriv (fun x : ℂ => x^b) z ≠ 0 := by
      rw [deriv_pow_field]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') (pow_ne_zero _ hz)
    have hA : AnalyticAt ℂ (fun x : ℂ => x^b) z := by fun_prop
    exact hA.hasStrictDerivAt.map_nhds_eq H

/-- The factor d(z)=u(z)^b of the normalized germ is open at each nearby z,
not just at the basepoint. -/
theorem normalized_parameter_open {b : ℕ} (hb : 0<b) {u : ℂ → ℂ}
    (hu : AnalyticAt ℂ u 0) (hud : deriv u 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), Filter.map (fun t => (u t)^b) (𝓝 z) = 𝓝 ((u z)^b) := by
  filter_upwards [hu.eventually_analyticAt,hu.deriv.continuousAt.tendsto.eventually_ne hud] with z hz hd
  change Filter.map ((fun t : ℂ => t^b) ∘ u) (𝓝 z) = _
  rw [← Filter.map_map,hz.hasStrictDerivAt.map_nhds_eq hd,power_nhds_everywhere hb]

/-- Both the ordinary trace and its neighborhoods of genuine pointed germs are
given by one and the same primitive chart. -/
theorem analytic_pair_two_reads {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf0 : f 0=0) (hne : ¬(∀ᶠ z in 𝓝 0, f z=0)) (hg : AnalyticAt ℂ g 0) :
    ∃ (l : ℕ) (G : ℂ → ℂ), 0<l ∧ AnalyticAt ℂ G 0 ∧
      (∃ r : ℝ, 0<r ∧ InjOn (fun s : ℂ => (s^l,G s)) (Metric.ball 0 r)) ∧
      imageRead (fun z : ℂ => (f z,g z)) 0 = traceGerm l G ∧
      germFamily (fun z : ℂ => (f z,g z)) 0 = germFamily (fun s : ℂ => (s^l,G s)) 0 := by
  obtain ⟨b,l,u,_,G,hb,hl,hu,_,hu0,_,hud,_,_,hG,hpair,hinj⟩ :=
    normalize_analytic_pair hf hf0 hne hg
  have ho := normalized_parameter_open hb hu hud
  have hd0 : (u 0)^b=0 := by rw [hu0,zero_pow hb.ne']
  let d (z:ℂ) := (u z)^b
  let R (s:ℂ) := (s^l,G s)
  have he : (fun z => (f z,g z)) =ᶠ[𝓝 0] R ∘ d := hpair
  refine ⟨l,G,hl,hG,hinj,?_,?_⟩
  · change Filter.map _ _ = Filter.map R (𝓝 0)
    rw [Filter.map_congr he,← Filter.map_map,ho.self_of_nhds,hd0]
  · simpa only [d,hd0] using germFamily_factor he ho

/-- Equal ordinary image germs of two genuine analytic parametrizations also define
equal filters of nearby pointed germs, even at their singular points. This is the
openness input for the disjoint-union-to-germ-surface quotient. -/
theorem equal_trace_equal_germFamily {f g F G : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0=0) (hfn : ¬(∀ᶠ z in 𝓝 0, f z=0))
    (hg : AnalyticAt ℂ g 0) (hF : AnalyticAt ℂ F 0) (hF0 : F 0=0)
    (hFn : ¬(∀ᶠ z in 𝓝 0, F z=0)) (hG : AnalyticAt ℂ G 0)
    (hEq : imageRead (fun z => (f z,g z)) 0 = imageRead (fun z => (F z,G z)) 0) :
    germFamily (fun z => (f z,g z)) 0 = germFamily (fun z => (F z,G z)) 0 := by
  obtain ⟨a,p,ha,hp,⟨r,hr,hi⟩,hp1,hp2⟩ := analytic_pair_two_reads hf hf0 hfn hg
  obtain ⟨b,q,hb,hq,⟨s,hs,hj⟩,hq1,hq2⟩ := analytic_pair_two_reads hF hF0 hFn hG
  have ht := hp1.symm.trans (hEq.trans hq1)
  obtain ⟨rfl,ζ,hζ,H⟩ := (traceGerm_eq_iff ha hb hp hq hr hs hi hj).mp ht
  have hz : ζ ≠ 0 := by rintro rfl; simp [zero_pow ha.ne'] at hζ
  let d (z:ℂ) := ζ*z
  have he : (fun z : ℂ => (z^a,p z)) =ᶠ[𝓝 0] (fun s : ℂ => (s^a,q s)) ∘ d := by
    filter_upwards [H] with z hz'
    exact Prod.ext (by simp [d,mul_pow,hζ]) hz'
  have ho : ∀ᶠ z in 𝓝 0, Filter.map d (𝓝 z) = 𝓝 (d z) :=
    .of_forall fun z => map_mul_left_nhds₀ hz z
  have hm : germFamily (fun z : ℂ => (z^a,p z)) 0 = germFamily (fun z : ℂ => (z^a,q z)) 0 := by
    simpa [d] using germFamily_factor he ho
  exact hp2.trans (hm.trans hq2.symm)

#print axioms equal_trace_equal_germFamily
end KiwiLean.R405
