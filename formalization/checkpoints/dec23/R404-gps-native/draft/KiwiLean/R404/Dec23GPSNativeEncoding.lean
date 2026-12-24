import KiwiLean.R404.Dec23GPSPhysicalQuadEncoding
import KiwiLean.R404.TriangularShortcutCompactRealize

/-! Literal bridge to the incumbent six-field quad and compact crossing
record. No boundary convention, shape class, tile, or crossing event is
changed; all four geometry identities are definitional. -/
noncomputable section
open Real Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSPlane

def fromNative (q : ShortcutQuad PhysicalPlane) : GPSQuad.Quad Plane :=
  ⟨q.chart,q.left,q.right,q.halfWidth,q.left_lt_right,q.width_pos⟩
def toNative (q : GPSQuad.Quad Plane) : ShortcutQuad PhysicalPlane :=
  ⟨q.chart,q.left,q.right,q.halfWidth,q.left_lt_right,q.width_pos⟩
theorem geom_exact (Q : ShortcutQuad PhysicalPlane) :
    GPSQuad.rectangle (fromNative Q) = Q.rectangle ∧ GPSQuad.side (fromNative Q) false = Q.firstSide ∧
    GPSQuad.side (fromNative Q) true = Q.lastSide := ⟨rfl,rfl,rfl⟩

theorem native_tiles (R : ℝ) (s : Site) : tile R s = equilateralVoronoiTile R s := rfl
theorem crossed_exact (q : ShortcutQuad PhysicalPlane) (V : Set PhysicalPlane) :
    GPSQuad.crossed V (fromNative q) ↔ q.crossedByCompact V := Iff.rfl

def quadTopology : ShortcutQuadTopology State where
  crossed k := {q | fromNative q ∈ k.crossed}
  fixedClosed q := GPSQuad.fixed_crossing_closed (fromNative q)
  openHits U V u v := by
    have H := GPSQuad.open_end_hits (X:=Plane) u v
    convert H using 1
    ext k
    exact ⟨fun ⟨q,hq,fu,lv⟩ => ⟨fromNative q,hq,fu,lv⟩,fun ⟨q,hq,fu,lv⟩ => ⟨toNative q,hq,fu,lv⟩⟩

def nativeEncoding : ShortcutCompactQuadStateEncoding quadTopology where
  encode R w := if h : 0 < R then encode R h w else encode 1 zero_lt_one w
  measurable R rp := by simpa only [dite_eq_left rp] using (continuous_encode R rp).measurable
  realizes R rp w := by
    intro q
    simp only [dite_eq_left rp]
    exact (encode_exact R rp w (fromNative q)).trans (crossed_exact q (openEquilateralTiles R w))

#print axioms geom_exact
#print axioms quadTopology
#print axioms nativeEncoding
end KiwiLean.R404.Triangular.GPSPlane
