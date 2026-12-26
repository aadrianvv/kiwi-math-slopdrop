import KiwiLean.R404.Dec26PhysicalTileCloud
import KiwiLean.R404.Dec26LiteralCoordinateMatch
import KiwiLean.R404.Dec26TileBagCoupling

/-! The exact full-hex, Cartesian-diameter CCK list on any finite
room. Every real list item is preconnected, whether or not its
vertices alone have the stipulated cutoff. The disconnected two-point
padding is therefore uniformly separated, on every mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory Metric TopologicalSpace Relation RimRead.CCKRoom KiwiLean.R404.GPSRoom
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

theorem physical_component_connected {R:ℝ}(p:0<R)(W:Set Site)(x:Site):
    IsPreconnected (footprint (cartTile R) W x):=by
  apply IsPreconnected.biUnion_of_reflTransGen (fun i _=>(tile_preconnected R i).image cart cart_cont.continuousOn)
  intro a ha b hb
  have wa:Walk W x a:=ha
  have wb:Walk W x b:=hb
  have path:=wa.symm.trans wb
  obtain ⟨start,steps⟩:=path
  clear hb wb
  induction steps with
  | refl=>exact .refl
  | @tail y z pre edge ih=>
    obtain ⟨q,qi,qj⟩:=meeting_of_adjacent p edge.1
    exact ih.tail ⟨⟨cart q,⟨q,qi,rfl⟩,⟨q,qj,rfl⟩⟩,wa.trans ⟨start,pre⟩⟩

theorem full_tile_padding {R:ℝ}(p:0<R)(W:Set Site)(fw:W.Finite)(d:ℝ):
    ∀C∈realTileBag p W fw d,(1/4:ℝ)≤dist C cckPad:=by
  rintro C ⟨i,rfl⟩
  apply connected_padding_gap _ (-1/2,0) (1/2,0) _ (physical_component_connected p W i.val)
  norm_num [Prod.dist_eq,Real.dist_eq]

theorem literal_cutoff_law {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)(W:ℕ→Ω→Set Site)(fw:∀n x,(W n x).Finite)(d:ℝ)
    (K:Ω→CartesianEnsemble)
    (src:∀n x,FiniteListing (realTileBag (rp n) (W n x) (fw n x) d))
    (lim:∀x,FiniteListing (K x))(conn:∀x,∀C∈K x,IsPreconnected (C:Set (ℝ×ℝ)))
    (mk:∀j,Measurable fun x=>dist ((lim x).padded cckPad j) cckPad)
    (coordlaw:∀j,TendstoInMeasure μ (fun n x=>(src n x).padded cckPad j) atTop (fun x=>(lim x).padded cckPad j)):
    TendstoInMeasure μ (fun n x=>realRetainedCenters (R n) (W n x) (fw n x) d) atTop K:=by
  have sep:∀x,∀C∈K x,(1/4:ℝ)≤dist C cckPad:=by
    intro x C hx
    apply connected_padding_gap C (-1/2,0) (1/2,0) _ (conn x C hx)
    norm_num [Prod.dist_eq,Real.dist_eq]
  have pos:(0:ℝ)<1/4:=by norm_num
  have L:=matching_in_probability_from_coordinates μ _ K src lim
    (listing_length_measurable K lim cckPad pos sep mk) cckPad pos
    (Eventually.of_forall (fun n x=>full_tile_padding (rp n) (W n x) (fw n x) d)) sep coordlaw
  apply in_measure_of_uniform_edist μ _ _ K (convergence_of_CCK_matching μ _ K L)
  intro δ dp
  have decay:Tendsto (fun n=>(2/3:ℝ)*(R n)⁻¹) atTop (𝓝 0):=by
    have inv:Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 (0:ℝ)):=tendsto_inv_atTop_zero.comp inf
    simpa only [mul_zero, Function.comp_apply] using inv.const_mul (2/3:ℝ)
  filter_upwards [decay.eventually_lt_const dp] with n near x
  exact (literal_pairing (rp n) (W n x) (fw n x) d).trans (ENNReal.ofReal_le_ofReal near.le)

#print axioms physical_component_connected
#print axioms literal_cutoff_law
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
