import KiwiLean.R404.Dec26PhysicalTileListing
import KiwiLean.R404.Dec25CorridorFixedAperture

/-! Any ordinary unmarked closed-boundary, full-hex cluster list on a
fixed nondegenerate domain can be used. The digitization is an arbitrary
finite site set; this lemma does not identify a boundary minimizer. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead RimRead.CCKRoom TopologicalSpace KiwiLean.R404.GPSRoom
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

structure FullTileList {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(F:ℕ→Ω→Config)
    (R:ℕ→ℝ)(rp:∀n,0<R n)(V:ℕ→Set Site)(fv:∀n,(V n).Finite)(colour:Bool)(d:ℝ) where
  K:Ω→CartesianEnsemble
  measurableLimit:Measurable K
  src:∀n x,FiniteListing (realTileBag (rp n) (V n∩{z|F n x z=colour})
    ((fv n).subset inter_subset_left) d)
  lim:∀x,FiniteListing (K x)
  connected:∀x,∀C∈K x,IsPreconnected (C:Set (ℝ×ℝ))
  measured:∀j,Measurable fun x=>dist ((lim x).padded cckPad j) cckPad
  converges:∀j,TendstoInMeasure μ (fun n x=>(src n x).padded cckPad j) atTop
    (fun x=>(lim x).padded cckPad j)

theorem canonical_read_limit {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mf:∀n,Measurable (F n))(R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    (V:ℕ→Set Site)(fv:∀n,(V n).Finite)(col:Bool)(a b:Bool→ℝ×ℝ){g d q:ℝ}
    (gap:AxisGap (a false) (b false) (a true) (b true) g)
    (qd:0<q)(qg:q<g/4)(q1:q≤1)(dg:d≤g/4)
    (src:FullTileList μ F R rp V fv col d)(good:∀ᵐx ∂μ,rectScore a b (src.K x)≠q):
    Tendsto (fun n=>μ.real (errors (F n ⁻¹' apertureRead (R n) (V n) col a b q)
      {ω|rectScore a b (src.K ω)<q})) atTop (𝓝 0):=by
  let W (n:ℕ)(x:Ω):=V n ∩ {z|F n x z=col}
  have fw(n:ℕ)(x:Ω):(W n x).Finite:=(fv n).subset inter_subset_left
  let B:=fun n x=>realRetainedCenters (R n) (W n x) (fw n x) d
  have law:TendstoInMeasure μ B atTop src.K:=
    literal_cutoff_law μ R rp inf W fw d src.K src.src src.lim src.connected src.measured src.converges
  have m:Measurable (fun x=>rectScore a b (src.K x)):=(continuous_rectScore ..).measurable.comp src.measurableLimit
  let S:=fun n=>F n ⁻¹' apertureRead (R n) (V n) col a b q
  have ms:∀n,MeasurableSet (S n):=fun n=>(measurable_apertureRead ..).preimage (mf n)
  have apart:∀p∈aperture (rectProbe a b) (fun _=>0) q false,∀z∈aperture (rectProbe a b) (fun _=>0) q true,
      d≤dist p z:=by
    intro x xx y yy
    apply dg.trans;apply separated_apertures (a false) (b false) (a true) (b true) gap qd qg
    · simpa only [aperture,rectProbe,mem_ofPred_eq,zero_add] using xx
    · simpa only [aperture,rectProbe,mem_ofPred_eq,zero_add] using yy
  apply one_room μ B src.K law _ (continuous_rectScore a b) q good (measurableSet_lt m measurable_const)
    (show Tendsto (fun _:ℕ=>q) atTop (𝓝 q) from tendsto_const_nhds)
    (show Tendsto (fun _:ℕ=>q) atTop (𝓝 q) from tendsto_const_nhds) S ms
  apply Eventually.of_forall
  intro n x
  have EQ:=score_after_tile_cutoff (cartCenter (R n)) (cartTile (R n))
    (cart_tile_center (R n)) (cart_tile_compact (rp n)) (W n x) (fw n x) d
    (rectProbe a b) (continuous_rectProbe a b)
    (fun i z=>show 0≤rectGauge (a i) (b i) (cartAxes z) from le_max_left ..) (fun _=>0) 1 q q1 apart
  have eq:(x∈S n)↔rectScore a b (B n x)<q:=by
    change across (W n x) ((cartCenter (R n)) ⁻¹' {z|rectProbe a b false z<q})
      ((cartCenter (R n)) ⁻¹' {z|rectProbe a b true z<q}) ↔
      GPSGate.manyScore (rectProbe a b) (continuous_rectProbe a b) (fun _=>0) 1
        (realRetainedCenters (R n) (W n x) (fw n x) d)<q
    simpa only [aperture,zero_add] using EQ
  exact ⟨eq.mpr,fun z=>(eq.mp z).le⟩

#print axioms canonical_read_limit
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
