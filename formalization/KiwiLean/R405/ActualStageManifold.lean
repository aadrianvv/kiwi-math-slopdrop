import KiwiLean.R405.StageCoordinateTransport
/-! # Constructing the actual holomorphic atlas from unnormalized original sheets
The input is only a local nonsingular parameter on the original sheet and an
ambient pair of analytic scalar observations near each image point. Each sheet
may ramify in the quotient. Both the charts and *all* the analytic transitions
are constructed, rather than supplied as manifold or normalization data. -/
namespace KiwiLean.R405
open Set Filter Function Topology Complex AtlasCertificate
open scoped Manifold ContDiff
noncomputable section

/-- Input data from the original coordinate t↦u+t of a planar collar. -/
structure CenteredSheet (D:Type*) [TopologicalSpace D] where
  param : D→ℂ→D
  center : ∀u,param u 0=u
  full : ∀u,∀ᶠ t in 𝓝 (0:ℂ),Filter.map (param u) (𝓝 t)=𝓝 (param u t)
  shift : ∀u,∀ᶠ z in 𝓝 (0:ℂ),(param (param u z)) =ᶠ[𝓝 0] (fun t => param u (t+z))

/-- The ambient, not intrinsic, charts used to see the original pair of
meromorphic functions. The first coordinate is centered at the image. -/
structure AmbientPairReads {D Y:Type*} [TopologicalSpace D] (P:ℕ→D→Y) (s:CenteredSheet D) where
  read : Y→Y→ℂ × ℂ
  undo : Y→ℂ × ℂ→Y
  centered : ∀y,(read y y).1=0
  back : ∀n u,undo (P n u) ∘ read (P n u) ∘ P n ∘ s.param u =ᶠ[𝓝 0] P n ∘ s.param u
  fst : ∀n u,AnalyticAt ℂ (Prod.fst ∘ read (P n u) ∘ P n ∘ s.param u) 0
  snd : ∀n u,AnalyticAt ℂ (Prod.snd ∘ read (P n u) ∘ P n ∘ s.param u) 0
  non : ∀n u,¬∀ᶠ t in 𝓝 (0:ℂ),(read (P n u) (P n (s.param u t))).1=0

theorem actual_stage_open_chart {D Y:Type*} [TopologicalSpace D]
    (P:ℕ→D→Y) (s:CenteredSheet D) (A:AmbientPairReads P s)
    (openP:∀n,IsOpenMap (stagePoint P n)) (n:ℕ) (u:D) :
    ∃e:OpenPartialHomeomorph (StageSurface P) ℂ,stagePoint P n u∈e.source ∧
      ∀x∈e.source,∃ v:D,stagePoint P n v=x ∧ AnalyticAt ℂ (e ∘ stagePoint P n ∘ s.param v) 0 := by
  let R:=P n ∘ s.param u
  let T:=A.read (P n u)
  let S:=A.undo (P n u)
  have f0:(T (R 0)).1=0 := by simp only [T,R,Function.comp_apply,s.center,A.centered]
  obtain ⟨d,V,_,vO,v0,dA,fib⟩:=analytic_pair_local_fibers (A.fst n u) f0 (A.non n u) (A.snd n u)
  obtain ⟨W,hW,ow,w0⟩:=eventually_nhds_iff.mp
    (((s.full u).and (s.shift u)).and (A.back n u).eventuallyEq_nhds)
  let U:=V∩W
  have op:IsOpen U:=vO.inter ow
  have z0:(0:ℂ)∈U:=⟨v0,w0⟩
  let π := stagePoint P n ∘ s.param u
  let p:=π ∘ ((↑):U→ℂ)
  let q:=d ∘ ((↑):U→ℂ)
  have hp (v:U) : Filter.map p (𝓝 v)=𝓝 (p v) := by
    change Filter.map ((stagePoint P n ∘ s.param u) ∘ ((↑):U→ℂ)) (𝓝 v)=_
    rw [←Filter.map_map,op.isOpenEmbedding_subtypeVal.map_nhds_eq,←Filter.map_map,
      (hW v v.2.2).1.1,(openP n).map_nhds_eq (stagePoint_continuous P n).continuousAt]
    rfl
  have hd (v:U) : Filter.map q (𝓝 v)=𝓝 (q v) := by
    change Filter.map (d ∘ ((↑):U→ℂ)) (𝓝 v)=_
    rw [←Filter.map_map,op.isOpenEmbedding_subtypeVal.map_nhds_eq,(dA v v.2.1).2]
    rfl
  have hr (v:U) : Filter.map (P n) (𝓝 (s.param u v)) = imageRead R v := by
    change _=Filter.map (P n ∘ s.param u) (𝓝 (v:ℂ))
    rw [←Filter.map_map,(hW v v.2.2).1.1]
  have hboth (v:U) : Filter.map S (imageRead (T ∘ R) v)=imageRead R v :=
    local_chart_read_back T S R (hW v v.2.2).2
  have hfib (a b:U) : p a=p b ↔ q a=q b := by
    change stagePoint P n (s.param u a)=stagePoint P n (s.param u b) ↔ d a=d b
    rw [stagePoint_eq_iff,hr a,hr b]
    have F := fib a a.2.1 b b.2.1
    change imageRead (T ∘ R) a = imageRead (T ∘ R) b ↔ d a=d b at F
    exact (show imageRead R a=imageRead R b ↔ imageRead (T ∘ R) a=imageRead (T ∘ R) b from
      ⟨fun h => by
         calc imageRead (T ∘ R) a=Filter.map T (imageRead R a) := imageRead_postcomp T R a
              _=Filter.map T (imageRead R b) := congrArg (Filter.map T) h
              _=imageRead (T ∘ R) b := (imageRead_postcomp T R b).symm,
       fun h => by rw [←hboth a,←hboth b,h]⟩).trans F
  obtain ⟨e,he,hrange,hdcoord⟩:=range_chart_with_coordinates p q
    (continuous_iff_continuousAt.mpr fun v => (hp v).le)
    (isOpenMap_iff_nhds_le.mpr fun v => (hp v).ge)
    (continuous_iff_continuousAt.mpr fun v => (hd v).le)
    (isOpenMap_iff_nhds_le.mpr fun v => (hd v).ge) hfib ⟨0,z0⟩
  have e0:p ⟨0,z0⟩=stagePoint P n u := by simp only [p,π,Function.comp_apply,s.center]
  refine ⟨e,e0 ▸ he,?_⟩
  intro x hx
  obtain ⟨w,rfl⟩ := hrange ▸ hx
  refine ⟨s.param u w,rfl,?_⟩
  have zero : (0:ℂ)+w=w := zero_add _
  have analytic:AnalyticAt ℂ (fun t:ℂ => d (t+w)) 0 :=
    AnalyticAt.comp (f:=fun t:ℂ => t+w) (zero.symm ▸ (dA w w.2.1).1) (by fun_prop)
  have tend : Tendsto (fun t:ℂ => t+w) (𝓝 0) (𝓝 (w:ℂ)) := by
    simpa only [id_eq,zero_add] using (continuousAt_id.add_const (w:ℂ) :
      ContinuousAt (fun t:ℂ => t+w) 0).tendsto
  apply analytic.congr
  filter_upwards [(hW w w.2.2).1.2,tend.eventually (op.mem_nhds w.2)] with t hst ht
  change d (t+w)=e (stagePoint P n (s.param (s.param u w) t))
  rw [hst]
  exact (hdcoord ⟨t+w,ht⟩).symm

/-- Construct the atlas of the original quotient. At a chart-overlap point the
analytic germ computed on a possibly different sheet is transported through
the ambient pointed filter; the actual branched map is never inverted. -/
def OriginalStageAtlasReads {D Y:Type*} [TopologicalSpace D] (P:ℕ→D→Y) (s:CenteredSheet D)
    [ChartedSpace ℂ (StageSurface P)] : Prop := ∀ n u (e:OpenPartialHomeomorph (StageSurface P) ℂ),
      e∈atlas ℂ (StageSurface P) → stagePoint P n u∈e.source →
        AnalyticAt ℂ (e ∘ stagePoint P n ∘ s.param u) 0

theorem actual_stage_analytic_manifold {D Y:Type*} [TopologicalSpace D]
    [TopologicalSpace Y] [T2Space Y] (P:ℕ→D→Y) (cont:∀n,Continuous (P n))
    (s:CenteredSheet D) (A:AmbientPairReads P s) (openP:∀n,IsOpenMap (stagePoint P n)) :
    ∃ cs:ChartedSpace ℂ (StageSurface P),letI := cs; IsManifold 𝓘(ℂ) ω (StageSurface P) ∧ OriginalStageAtlasReads P s := by
  classical
  have raw (x:StageSurface P):∃n u,stagePoint P n u=x := by
    induction x using Quotient.inductionOn' with | _ z => exact ⟨z.1,z.2,rfl⟩
  choose i a name using raw
  choose E center read using fun x => actual_stage_open_chart P s A openP (i x) (a x)
  let cs:ChartedSpace ℂ (StageSurface P) := {
    atlas:=range E
    chartAt:=E
    mem_chart_source:=fun x => (by simpa only [name x] using center x)
    chart_mem_atlas:=fun x => mem_range_self x }
  let : ChartedSpace ℂ (StageSurface P):=cs
  let p (x:StageSurface P) := stagePoint P (i x) ∘ s.param (a x)
  have pc (x:StageSurface P) : p x 0=x := by simp only [p,Function.comp_apply,s.center,name]
  have pf (x:StageSurface P) : Filter.map (p x) (𝓝 0)=𝓝 x := by
    rw [show p x=stagePoint P (i x) ∘ s.param (a x) from rfl,←Filter.map_map,
      (s.full _).self_of_nhds,s.center,(openP _).map_nhds_eq (stagePoint_continuous P _).continuousAt,name]
  have tested : OriginalStageAtlasReads P s := by
    intro j u e he hx
    change e∈range E at he
    obtain ⟨o,rfl⟩:=he
    obtain ⟨v,rep,ha⟩:=read o (stagePoint P j u) hx
    have sameVal : P (i o) v=P j u := congrArg (surfaceValue P cont) rep
    let y:=P (i o) v
    have T:=stage_coordinate_transfer P (i o) j (s.param v) (s.param u) (s.full _) (s.full _)
      (by simpa only [s.center] using rep) (A.read y) (A.undo y) (A.back _ _)
      (by simpa only [y,sameVal] using A.back j u)
      (A.fst _ _) (by simpa only [y,sameVal] using A.fst j u)
      (A.snd _ _) (by simpa only [y,sameVal] using A.snd j u)
      (by simp only [y,s.center,A.centered])
      (by simp only [y,sameVal,s.center,A.centered])
      (A.non _ _) (by simpa only [y,sameVal] using A.non j u) (E o)
    exact T.mp ha
  refine ⟨cs,common_sheet_analytic_manifold p pc (fun x => (pf x).le) ?_,tested⟩
  intro e he x hx
  exact ⟨tested (i x) (a x) e he (by rw [name x];exact hx),open_chart_nonconstant e hx (p x) (pf x)⟩

#print axioms actual_stage_open_chart
#print axioms actual_stage_analytic_manifold
end
end KiwiLean.R405
