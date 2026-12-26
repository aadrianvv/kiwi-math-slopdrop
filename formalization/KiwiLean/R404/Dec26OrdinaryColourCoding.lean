import KiwiLean.R404.Dec26CanonicalTilePorts
import KiwiLean.R398.Dec23CriticalColorReversal

/-! The two colours do not call for a two-colour marked cluster theorem.
It suffices to apply a one-colour ordinary list theorem to the original
microscopic sample and its *literal* global complement, under the same
coupling. Equality in distribution of separately sampled fields does
not supply that common-coupling premise. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead RimRead.CCKRoom TopologicalSpace KiwiLean.R404.GPSRoom
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

def redRepresentative (c:Bool)(x:Config):Config:=if c then x else flipColors x

theorem red_sites (c:Bool)(x:Config):{z|redRepresentative c x z=true}={z|x z=c}:=by
  ext i
  cases c <;> cases h : x i <;> simp [redRepresentative,flipColors,h]

theorem red_law (c:Bool):MeasurePreserving (redRepresentative c) (siteLaw critical) (siteLaw critical):=by
  cases c
  · exact ⟨measurable_flipColors,criticalLaw_map_flip⟩
  · exact MeasurePreserving.id _

private def listingTransport {A B:CartesianEnsemble}(h:A=B)(a:FiniteListing A):FiniteListing B:=h ▸ a

private theorem padded_transport {A B:CartesianEnsemble}(h:A=B)(a:FiniteListing A)(j:ℕ):
    (listingTransport h a).padded cckPad j=a.padded cckPad j:=by subst B; rfl

def FullTileList.from_red {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}{F:ℕ→Ω→Config}
    {R:ℕ→ℝ}{rp:∀n,0<R n}{V:ℕ→Set Site}{fv:∀n,(V n).Finite}{c:Bool}{d:ℝ}
    (L:FullTileList μ (fun n x=>redRepresentative c (F n x)) R rp V fv true d):
    FullTileList μ F R rp V fv c d:=by
  have E (n:ℕ)(x:Ω):
      realTileBag (rp n) (V n ∩ {z|redRepresentative c (F n x) z=true}) ((fv n).subset inter_subset_left) d =
        realTileBag (rp n) (V n ∩ {z|F n x z=c}) ((fv n).subset inter_subset_left) d:=by rw [red_sites]
  refine ⟨L.K,L.measurableLimit,(fun n x => listingTransport (E n x) (L.src n x)),
    L.lim,L.connected,L.measured,?_⟩
  intro j
  simpa only [padded_transport] using L.converges j

#print axioms red_law
#print axioms FullTileList.from_red
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
