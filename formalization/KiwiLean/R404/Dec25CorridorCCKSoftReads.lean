import KiwiLean.R404.Dec25CorridorCartesianClearance
import KiwiLean.R404.Dec25CorridorMeasurableCross
import KiwiLean.R404.Dec25CorridorCCKMatching
import KiwiLean.R404.Dec25CorridorCalibratedCCKLeaf
import KiwiLean.R404.Dec23AreaContinuityLevels

/-! Literal application of the ordinary Camia--Conijn--Kiss closed
boundary cluster matching, at one physical Cartesian diameter cutoff.
The same sample supplies every hit. No matching of marked clusters,
aperture bits, or conditional crossings enters as a source prior. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead RimRead.CCKRoom Filter Set MeasureTheory TopologicalSpace
open KiwiLean.R404.GPSRoom KiwiLean.R404.GPSGate
open scoped ENNReal Topology Classical

abbrev CartesianEnsemble:=Compacts (NonemptyCompacts (ℝ×ℝ))
local instance ensembleBorelMeas:MeasurableSpace CartesianEnsemble:=borel _
local instance ensembleBorel:BorelSpace CartesianEnsemble:=⟨rfl⟩

def colouredRoomBag (R:ℝ)(D:Rect)(u:Config)(b:Bool)(d:ℝ):CartesianEnsemble:=
  roomBag (cartCenter R) (D.sites∩{z|u z=b}) (D.finite_sites.subset inter_subset_left) d

def softPort (R:ℝ)(a b:ℝ×ℝ)(q:ℝ):Set Site:=
  (cartCenter R) ⁻¹' {z|rectGauge a b (cartAxes z)<q}

theorem cck_soft_reads {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mf:∀n,Measurable (F n))
    (D:ℕ→Rect)(R:ℕ→ℝ)(col:Bool)(a b:Bool→ℝ×ℝ){g h:ℝ}(gp:0<g)(hp:0<h)
    (gap:AxisGap (a false) (b false) (a true) (b true) g)
    (K:Ω→CartesianEnsemble)(mk:Measurable K)
    (matchLaw:∀e:ℝ,0<e→Tendsto (fun n=>μ {ω|¬matched
      (colouredRoomBag (R n) (D n) (F n ω) col (g/4)) (K ω) e}) atTop (𝓝 0)):
    ∃q:ℝ,0<q ∧ q<h ∧ eventCauchy μ (fun n=> F n ⁻¹'
      colourCross (D n).sites (softPort (R n) (a false) (b false) q)
        (softPort (R n) (a true) (b true) q) col):=by
  let f (i:Bool)(z:ℝ×ℝ):ℝ:=rectGauge (a i) (b i) (cartAxes z)
  have fc (i:Bool):Continuous (f i):=(continuous_rectGauge ..).comp continuous_cartAxes
  have fn (i:Bool)(z:ℝ×ℝ):0≤f i z:=le_max_left .. 
  let S:=manyScore f fc (fun _=>0) 1
  have ms:Measurable (fun ω=>S (K ω)):=(continuous_manyScore ..).measurable.comp mk
  obtain ⟨q,⟨qp,qb⟩,good⟩:=KiwiLean.R404.UnmarkedArea.common_area_continuity_level μ
    (fun _ ω=>S (K ω)) (fun _=>ms) (lt_min hp (lt_min (show 0<g/4 by linarith) zero_lt_one))
  have small:=lt_min_iff.mp qb
  have more:=lt_min_iff.mp small.2
  have reg:∀ᵐx ∂μ,S (K x)≠q:=by
    apply ae_iff.mpr;simpa only [not_not] using good 0
  let W (n:ℕ)(ω:Ω):Set Site:=(D n).sites∩{z|F n ω z=col}
  have fw(n:ℕ)(x:Ω):(W n x).Finite:=(D n).finite_sites.subset inter_subset_left
  have law:=convergence_of_CCK_matching μ _ K matchLaw
  let src (n:ℕ):=F n ⁻¹' colourCross (D n).sites (softPort (R n) (a false) (b false) q)
       (softPort (R n) (a true) (b true) q) col
  have raw (n:ℕ):MeasurableSet (src n):=(measurable_colourCross ..).preimage (mf n)
  have exact_src (n:ℕ):src n={ω| across (W n ω)
     (cartCenter (R n) ⁻¹' aperture f (fun _=>0) q false)
     (cartCenter (R n) ⁻¹' aperture f (fun _=>0) q true)}:=by
    simp only [aperture,zero_add];rfl
  have source (n:ℕ):MeasurableSet {ω| across (W n ω)
     (cartCenter (R n) ⁻¹' aperture f (fun _=>0) q false)
     (cartCenter (R n) ⁻¹' aperture f (fun _=>0) q true)}:=exact_src n ▸ raw n
  have apart:∀p∈aperture f (fun _=>0) q false,∀z∈aperture f (fun _=>0) q true,g/4≤dist p z:=by
    intro x xx y yy;apply separated_apertures (a false) (b false) (a true) (b true) gap qp more.1
    · simpa only [aperture,mem_ofPred_eq,zero_add] using xx
    · simpa only [aperture,mem_ofPred_eq,zero_add] using yy
  have C:=crossing_from_CCK μ (fun n=>cartCenter (R n)) W fw (g/4) K law f fc fn
     (fun _=>0) 1 q (fun _=>q) reg (measurableSet_lt ms measurable_const) source
     (tendsto_const_nhds) (Filter.Eventually.of_forall (fun _=>⟨more.2.le,apart⟩))
  refine ⟨q,qp,small.1,eventCauchy_of_read_limit μ src {x|S (K x)<q} ?_⟩
  simpa only [exact_src] using C

#print axioms cck_soft_reads
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

