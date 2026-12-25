import KiwiLean.R404.Dec25CorridorSnappedCuts
import KiwiLean.R404.Dec25CorridorRectSource

/-! No per-mesh occupation, endpoint, or intersection tests are input:
one-site integer strata decide all shared-boundary clipping exactly.
The same ordinary unmarked rectangle source handles every pair of
separated banks and the Boolean readouts of any finite collection. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical

theorem SnapPort.clip_stable (P D:SnapPort)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (x y:ℕ→ℝ→ℤ)(cx:∀a,Tendsto (fun n=>(x n a:ℝ)/R n) atTop (𝓝 a))
    (cy:∀a,Tendsto (fun n=>(y n a:ℝ)/R n) atTop (𝓝 a)):
    (∀ᶠ n in atTop,((P.digitize x y n).clip (D.digitize x y n)).sites.Nonempty) ∨
      ∀ᶠ n in atTop,((P.digitize x y n).clip (D.digitize x y n)).sites=∅:=by
  have stable:=P.meets_correct D R rp inf x y cx cy
  by_cases hit:P.meets D
  · exact .inl (stable.mono (fun _ z=>z.mpr hit))
  exact .inr (stable.mono (fun _ z=>Set.not_nonempty_iff_eq_empty.mp (fun h=>hit (z.mp h))))

theorem snapped_rectangular_leaf {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (D P Q:SnapPort)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (x y:ℕ→ℝ→ℤ)(cx:∀a,Tendsto (fun n=>(x n a:ℝ)/R n) atTop (𝓝 a))
    (cy:∀a,Tendsto (fun n=>(y n a:ℝ)/R n) atTop (𝓝 a))(col:Bool)
    (c:ℝ×ℝ)(kernel:aboutKernel c D.lower D.upper){g:ℝ}(gp:0<g)
    (gap:AxisGap P.lower P.upper Q.lower Q.upper g)
    (cck:FixedRectComponents μ F R c D.lower D.upper col (g/8)):
    eventCauchy μ (fun n=>F n ⁻¹' colourCross (D.digitize x y n).sites
      (P.digitize x y n).sites (Q.digitize x y n).sites col):=
  clipped_rectangle_from_ordinary μ F mp _ _ _ R rp inf col c _ _ kernel
    (D.limits R inf x y cx cy) gp (P.limits R inf x y cx cy) (Q.limits R inf x y cx cy) gap
    (P.clip_stable D R rp inf x y cx cy) (Q.clip_stable D R rp inf x y cx cy) cck

theorem crossed_finite_unions {I J:Type*}(D:Set Site)(P:I→Set Site)(Q:J→Set Site)(b:Bool):
    colourCross D (⋃i,P i) (⋃j,Q j) b=⋃i,⋃j,colourCross D (P i) (Q j) b:=by
  ext u;constructor
  · rintro ⟨x,xt,y,yt,path⟩
    obtain ⟨i,xi⟩:=mem_iUnion.mp xt
    obtain ⟨j,yj⟩:=mem_iUnion.mp yt
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,x,xi,y,yj,path⟩⟩
  intro hit
  obtain ⟨i,j,h⟩:=mem_iUnion₂.mp hit
  obtain ⟨x,xt,y,yt,path⟩:=h
  exact ⟨x,mem_iUnion.mpr ⟨i,xt⟩,y,mem_iUnion.mpr ⟨j,yt⟩,path⟩

theorem finite_terminal_union {Ω I J:Type*}[MeasurableSpace Ω][Fintype I][Fintype J]
    (μ:Measure Ω)[IsFiniteMeasure μ](F:ℕ→Ω→Config)(D:ℕ→Set Site)
    (P:I→ℕ→Set Site)(Q:J→ℕ→Set Site)(b:Bool)
    (good:∀i j,eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n) (P i n) (Q j n) b)):
    eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n) (⋃i,P i n) (⋃j,Q j n) b):=by
  let E(i:I×J)(n:ℕ):Set Ω:=F n ⁻¹' colourCross (D n) (P i.1 n) (Q i.2 n) b
  refine eventCauchy_congr (Filter.Eventually.of_forall (fun n=>?_))
    (eventCauchy_formula μ E (fun i=>good i.1 i.2) (fun bits=>∃i,bits i=true))
  ext w
  simp only [crossed_finite_unions,mem_preimage,mem_iUnion,mem_ofPred_eq,E,decide_eq_true_eq]
  exact ⟨fun ⟨i,j,h⟩=>⟨(i,j),h⟩,fun ⟨⟨i,j⟩,h⟩=>⟨i,j,h⟩⟩

#print axioms snapped_rectangular_leaf
#print axioms finite_terminal_union
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

