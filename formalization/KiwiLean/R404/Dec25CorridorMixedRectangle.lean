import KiwiLean.R404.Dec25CorridorRectangleDistance
import KiwiLean.R404.Dec25CorridorAllRectangleRanks

/-! A freshly generated child query has no prescribed limiting type.
If it is macroscopically separated infinitely often, the limiting
rectangles themselves have a positive gap in one fixed axis. Otherwise
the overlapping-line alternative alone determines the read. No claim
that disjointness stabilizes as a Boolean stratum is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R398.Arm KiwiLean.R404.GPSRoom
open scoped ENNReal Classical Topology

theorem rectangle_gap_or_hit {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (D P Q:ℕ→Rect)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    {l h a b c d:ℝ×ℝ}(dl:PortLimit R D l h)(pl:PortLimit R P a b)(ql:PortLimit R Q c d)
    {g:ℝ}(gp:0<g)(col:Bool)
    (stP:(∀ᶠ n in atTop,((P n).clip (D n)).sites.Nonempty) ∨ ∀ᶠ n in atTop,((P n).clip (D n)).sites=∅)
    (stQ:(∀ᶠ n in atTop,((Q n).clip (D n)).sites.Nonempty) ∨ ∀ᶠ n in atTop,((Q n).clip (D n)).sites=∅)
    {e:ℕ→ℝ}(vanish:Tendsto e atTop (𝓝 0))
    (dichotomy:∀ᶠ n in atTop,(∀x∈((P n).clip (D n)).sites,∀y∈((Q n).clip (D n)).sites,g<(latticeDist x y:ℝ)/R n) ∨
      (siteLaw critical).real (colourCross (D n).sites (P n).sites (Q n).sites col)ᶜ≤e n)
    (cck:∀o:ℝ×ℝ,aboutKernel o l h → FixedRectComponents μ F R o l h col ((g/2)/8)):
    eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n).sites (P n).sites (Q n).sites col):=by
  rcases stP with pn|pe
  swap
  · exact empty_clipped_port μ F D P Q col (pe.mono fun _ eq=>.inl eq)
  rcases stQ with qn|qe
  swap
  · exact empty_clipped_port μ F D P Q col (qe.mono fun _ eq=>.inr eq)
  let P':=fun n=>(P n).clip (D n)
  let Q':=fun n=>(Q n).clip (D n)
  let apart:=fun n=>∀x∈(P' n).sites,∀y∈(Q' n).sites,g<(latticeDist x y:ℝ)/R n
  by_cases hits:∃ᶠ n in atTop,apart n
  · have gpos:=half_pos gp
    have away:=cofinal_rectangle_gap R rp inf P' Q' (pl.clip rp dl) (ql.clip rp dl) gp
      ((hits.and_eventually (pn.and qn)).mono (fun n z=>⟨z.2.1,z.2.2,z.1⟩))
    apply eventCauchy_congr (B:=fun n=>F n ⁻¹' colourCross (D n).sites (P' n).sites (Q' n).sites col)
      (Eventually.of_forall fun n=>congrArg (fun s=>F n ⁻¹' s) (colourCross_clip ..))
    apply rectangle_all_ranks μ F mp D P' Q' R rp inf dl (pl.clip rp dl) (ql.clip rp dl) gpos away col _ cck
    exact (pn.and qn).mono fun _ z=>⟨Rect.clip_inside ..,Rect.clip_inside ..,z⟩
  have full:∀ᶠ n in atTop,(siteLaw critical).real (colourCross (D n).sites (P n).sites (Q n).sites col)ᶜ≤e n:=
    (dichotomy.and (not_frequently.mp hits)).mono fun _ z=>z.1.resolve_left z.2
  apply eventCauchy_of_read_limit μ _ univ
  have E(n:ℕ):errors (F n ⁻¹' colourCross (D n).sites (P n).sites (Q n).sites col) univ =
      F n ⁻¹' (colourCross (D n).sites (P n).sites (Q n).sites col)ᶜ:=by
    ext x; simp [errors]
  simp_rw [E]
  apply squeeze_zero' (Eventually.of_forall fun _=>measureReal_nonneg) _ vanish
  filter_upwards [full] with n cost
  rw [(mp n).measureReal_preimage (measurable_colourCross ..).compl.nullMeasurableSet]
  exact cost

#print axioms rectangle_gap_or_hit
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
