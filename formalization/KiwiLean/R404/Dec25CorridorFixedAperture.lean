import KiwiLean.R404.Dec25CorridorCCKSoftReads

/-! Regular common hit tests for arbitrary finite digitizations of a
fixed ordinary domain. Its lattice boundary need not itself be a
coordinate rectangle. Diameter is in the physical Cartesian plane;
only one unmarked component ensemble (one colour, one cutoff) is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead RimRead.CCKRoom Filter Set MeasureTheory TopologicalSpace
open KiwiLean.R404.GPSRoom KiwiLean.R404.GPSGate
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

def rectProbe (a b:Bool→ℝ×ℝ)(i:Bool)(z:ℝ×ℝ):ℝ:=rectGauge (a i) (b i) (cartAxes z)
theorem continuous_rectProbe (a b:Bool→ℝ×ℝ)(i:Bool):Continuous (rectProbe a b i):=
  (continuous_rectGauge ..).comp continuous_cartAxes
def rectScore (a b:Bool→ℝ×ℝ):CartesianEnsemble→ℝ:=manyScore (rectProbe a b) (continuous_rectProbe a b) (fun _=>0) 1
theorem continuous_rectScore (a b:Bool→ℝ×ℝ):Continuous (rectScore a b):=continuous_manyScore ..
def finiteColourBag (R:ℝ)(V:Set Site)(fv:V.Finite)(u:Config)(b:Bool)(d:ℝ):CartesianEnsemble:=
  roomBag (cartCenter R) (V∩{z|u z=b}) (fv.subset inter_subset_left) d
def apertureRead (R:ℝ)(V:Set Site)(col:Bool)(a b:Bool→ℝ×ℝ)(q:ℝ):Set Config:=
  colourCross V (softPort R (a false) (b false) q) (softPort R (a true) (b true) q) col

theorem measurable_apertureRead (R:ℝ)(V:Set Site)(col:Bool)(a b:Bool→ℝ×ℝ)(q:ℝ):MeasurableSet (apertureRead R V col a b q):=
  measurable_colourCross ..

theorem apertureRead_mono (R:ℝ){V U:Set Site}(vu:V⊆U)(col:Bool)(a b:Bool→ℝ×ℝ)(q:ℝ):
    apertureRead R V col a b q⊆apertureRead R U col a b q:=by
  rintro u ⟨x,px,y,py,path⟩
  exact ⟨x,px,y,py,path.mono (inter_subset_inter vu (Subset.rfl : {z|u z=col} ⊆ {z|u z=col}))⟩

theorem fixed_aperture_from_matching {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mf:∀n,Measurable (F n))(V:ℕ→Set Site)(fv:∀n,(V n).Finite)
    (R:ℕ→ℝ)(col:Bool)(a b:Bool→ℝ×ℝ){g d q:ℝ}
    (gap:AxisGap (a false) (b false) (a true) (b true) g)
    (qd:0<q)(qg:q<g/4)(q1:q≤1)(dg:d≤g/4)
    (K:Ω→CartesianEnsemble)(mk:Measurable K)(reg:∀ᵐx ∂μ,rectScore a b (K x)≠q)
    (matchLaw:∀e:ℝ,0<e→Tendsto (fun n=>μ {ω|¬matched
      (finiteColourBag (R n) (V n) (fv n) (F n ω) col d) (K ω) e}) atTop (𝓝 0)):
    Tendsto (fun n=>μ.real (errors (F n ⁻¹' apertureRead (R n) (V n) col a b q)
      {ω|rectScore a b (K ω)<q})) atTop (𝓝 0):=by
  let f:=rectProbe a b
  let W (n:ℕ)(x:Ω):=V n∩{z|F n x z=col}
  have fw(n:ℕ)(x:Ω):(W n x).Finite:=(fv n).subset inter_subset_left
  have law:=convergence_of_CCK_matching μ _ K matchLaw
  have src (n:ℕ):F n ⁻¹' apertureRead (R n) (V n) col a b q={ω| across (W n ω)
    (cartCenter (R n) ⁻¹' aperture f (fun _=>0) q false)
    (cartCenter (R n) ⁻¹' aperture f (fun _=>0) q true)}:=by
    simp only [aperture,zero_add];rfl
  have raw (n:ℕ):MeasurableSet {ω|across (W n ω)
    (cartCenter (R n) ⁻¹' aperture f (fun _=>0) q false)
    (cartCenter (R n) ⁻¹' aperture f (fun _=>0) q true)}:=
    src n ▸ (measurable_apertureRead ..).preimage (mf n)
  have apart:∀p∈aperture f (fun _=>0) q false,∀z∈aperture f (fun _=>0) q true,d≤dist p z:=by
    intro x xx y yy;apply dg.trans;apply separated_apertures (a false) (b false) (a true) (b true) gap qd qg
    · simpa only [f,rectProbe,aperture,mem_ofPred_eq,zero_add] using xx
    · simpa only [f,rectProbe,aperture,mem_ofPred_eq,zero_add] using yy
  have C:=crossing_from_CCK μ (fun n=>cartCenter (R n)) W fw d K law f (continuous_rectProbe a b)
    (fun i z=>show 0≤rectGauge (a i) (b i) (cartAxes z) from le_max_left ..) (fun _=>0) 1 q
    (fun _=>q) reg (measurableSet_lt ((continuous_rectScore a b).measurable.comp mk) measurable_const)
    raw tendsto_const_nhds (Filter.Eventually.of_forall (fun _=>⟨q1,apart⟩))
  simpa only [src,rectScore,f] using C

#print axioms fixed_aperture_from_matching
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

