import KiwiLean.R404.Dec25CorridorPublishedRectangles
import KiwiLean.R404.Dec25CorridorClippedPorts

/-! The published-input interface is deliberately only about ordinary
fixed-domain, unmarked clusters at one positive physical diameter.
Nothing about clipped terminals or near-critical cluster statistics
occurs in it. The comparison domains depend on the limiting room but
not on the location or thickness of the two ports. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory TopologicalSpace KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

def FixedRectComponents {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(F:ℕ→Ω→Config)
    (R:ℕ→ℝ)(c lo hi:ℝ×ℝ)(col:Bool)(d:ℝ):Prop:=
  ∃ V:Bool→ℕ→ℕ→Set Site,∃ fv:∀j i n,(V j i n).Finite,
    (∀j i,∀ᶠ n in atTop,axialAt (R n) ⁻¹' aboutRect c lo hi (roomFactor j i) ⊆ V j i n) ∧
    (∀i (ε:ℝ),0<ε→∀ᶠ n in atTop,∀w∈domainDual (V false i n) (R n),
      ∃z∈frontier (nativeAxes ⁻¹' aboutRect c lo hi (roomFactor false i)),dist w z<ε) ∧
    ∃ K:Ω→CartesianEnsemble,Measurable K ∧ ∃ B:Bool→ℕ→Ω→CartesianEnsemble,
    (∀j i,Measurable (B j i)) ∧ (∀j i,Measure.map (B j i) μ = Measure.map
      (fun x=>imageBag (c.1+c.2/2,Real.sqrt 3*c.2/2) (roomFactor j i) (K x)) μ) ∧
    (∀j i (e:ℝ),0<e→Tendsto (fun n=>μ {ω|¬matched
      (finiteColourBag (R n) (V j i n) (fv j i n) (F n ω) col (roomFactor j i*d)) (B j i ω) e}) atTop (𝓝 0))

theorem AxisGap.clip {a b d e l h:ℝ×ℝ}{g:ℝ}(gap:AxisGap a b d e g):
    AxisGap (coordMax a l) (coordMin b h) (coordMax d l) (coordMin e h) g:=by
  rcases gap with H|H|H|H
  · exact Or.inl ((add_le_add (min_le_left b.1 h.1) (le_refl g)).trans (H.trans (le_max_left ..)))
  · exact Or.inr (.inl ((add_le_add (min_le_left e.1 h.1) (le_refl g)).trans (H.trans (le_max_left ..))))
  · exact Or.inr (.inr (.inl ((add_le_add (min_le_left b.2 h.2) (le_refl g)).trans (H.trans (le_max_left ..)))))
  exact Or.inr (.inr (.inr ((add_le_add (min_le_left e.2 h.2) (le_refl g)).trans (H.trans (le_max_left ..)))))

theorem clipped_rectangle_from_ordinary {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (D P Q:ℕ→Rect)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (col:Bool)(c lo hi:ℝ×ℝ)(kernel:aboutKernel c lo hi)(axis:PortLimit R D lo hi)
    {al ah bl bh:ℝ×ℝ}{g:ℝ}(gp:0<g)(pg:PortLimit R P al ah)(qg:PortLimit R Q bl bh)
    (gap:AxisGap al ah bl bh g)
    (stP:(∀ᶠ n in atTop,((P n).clip (D n)).sites.Nonempty) ∨ ∀ᶠ n in atTop,((P n).clip (D n)).sites=∅)
    (stQ:(∀ᶠ n in atTop,((Q n).clip (D n)).sites.Nonempty) ∨ ∀ᶠ n in atTop,((Q n).clip (D n)).sites=∅)
    (cck:FixedRectComponents μ F R c lo hi col (g/8)):
    eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n).sites (P n).sites (Q n).sites col):=by
  rcases stP with useP|absent
  · rcases stQ with useQ|absent
    · let P':=fun n=>(P n).clip (D n)
      let Q':=fun n=>(Q n).clip (D n)
      let a:Bool→ℝ×ℝ:=fun j=>if j then coordMax bl lo else coordMax al lo
      let b:Bool→ℝ×ℝ:=fun j=>if j then coordMin bh hi else coordMin ah hi
      obtain ⟨V,fv,enc,wl,K,mk,B,mb,sim,law⟩:=cck
      refine eventCauchy_congr (B:=fun n=>F n ⁻¹' colourCross (D n).sites (P' n).sites (Q' n).sites col)
        (Eventually.of_forall (fun n=>congrArg (fun s=>F n ⁻¹' s) (colourCross_clip ..))) ?_
      apply sharp_leaf_from_canonical_components μ F mp D P' Q' R rp inf col c lo hi kernel axis
        a b gp (pg.clip rp axis) (qg.clip rp axis) (AxisGap.clip gap) _ V fv enc wl K mk B mb sim law
      filter_upwards [useP,useQ] with n p q
      exact ⟨Rect.clip_inside ..,Rect.clip_inside ..,Rect.nonempty_iff _ |>.mp p |>.1,
        Rect.nonempty_iff _ |>.mp p |>.2,Rect.nonempty_iff _ |>.mp q⟩
    exact empty_clipped_port μ F D P Q col (absent.mono fun _ eq=>.inr eq)
  exact empty_clipped_port μ F D P Q col (absent.mono fun _ eq=>.inl eq)

#print axioms clipped_rectangle_from_ordinary
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

