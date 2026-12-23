import KiwiLean.R404.Dec23GPSPhysicalQuadEncoding
import KiwiLean.R404.Dec23InteriorCompactRealize

/-! Literal bridge to the incumbent six-field quad and compact crossing
record. No boundary convention, shape class, tile, or crossing event is
changed; all four geometry identities are definitional. -/
noncomputable section
open Real Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSPlane

def interiorFromNative (q : ShortcutQuad PhysicalPlane) : GPSQuad.Quad Plane :=
  ⟨q.chart,q.left,q.right,q.halfWidth,q.left_lt_right,q.width_pos⟩
def interiorToNative (q : GPSQuad.Quad Plane) : ShortcutQuad PhysicalPlane :=
  ⟨q.chart,q.left,q.right,q.halfWidth,q.left_lt_right,q.width_pos⟩
theorem interior_geom_exact (Q : ShortcutQuad PhysicalPlane) :
    GPSQuad.rectangle (interiorFromNative Q) = Q.rectangle ∧ GPSQuad.side (interiorFromNative Q) false = Q.firstSide ∧
    GPSQuad.side (interiorFromNative Q) true = Q.lastSide := ⟨rfl,rfl,rfl⟩

theorem interior_native_tiles (R : ℝ) (s : Site) : tile R s = equilateralVoronoiTile R s := rfl
theorem interior_crossed_exact (q : ShortcutQuad PhysicalPlane) (V : Set PhysicalPlane) :
    GPSQuad.crossed V (interiorFromNative q) ↔ q.interiorCompactCrossed V := Iff.rfl

def interiorQuadTopology : ShortcutQuadTopology State where
  crossed k := {q | interiorFromNative q ∈ k.crossed}
  fixedClosed q := GPSQuad.fixed_crossing_closed (interiorFromNative q)
  openHits U V u v := by
    have H := GPSQuad.open_end_hits (X:=Plane) u v
    convert H using 1
    ext k
    exact ⟨fun ⟨q,hq,fu,lv⟩ => ⟨interiorFromNative q,hq,fu,lv⟩,fun ⟨q,hq,fu,lv⟩ => ⟨interiorToNative q,hq,fu,lv⟩⟩

def interiorEncode (R : ℝ) (w : Config) : State :=
  if h : 0 < R then encode R h w else encode 1 zero_lt_one w

theorem interiorEncode_measurable (R : ℝ) (rp : 0 < R) : Measurable (interiorEncode R) := by
  have H : interiorEncode R = encode R rp := by
    funext w
    simp only [interiorEncode,dite_eq_left rp]
  rw [H]
  exact (continuous_encode R rp).measurable

theorem interiorEncode_realizes (R : ℝ) (rp : 0 < R) (w : Config) (q : ShortcutQuad PhysicalPlane) :
    q ∈ interiorQuadTopology.crossed (interiorEncode R w) ↔ q.interiorCompactCrossed (openEquilateralTiles R w) := by
  change interiorFromNative q ∈ (interiorEncode R w).crossed ↔ _
  simp only [interiorEncode,dite_eq_left rp]
  exact (encode_exact R rp w (interiorFromNative q)).trans (interior_crossed_exact q (openEquilateralTiles R w))

#print axioms interior_geom_exact
#print axioms interiorQuadTopology
#print axioms interiorEncode_realizes
end KiwiLean.R404.Triangular.GPSPlane
