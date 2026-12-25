import KiwiLean.R404.Dec24GPSLiteralTileState
import KiwiLean.R404.Dec24GPSGaugeQuotient
/-! Genuine bounded-domain GPS records: boundary-gauge quads with compact
image INSIDE the observation disk. Quotient zero-distance tests, then use
the hit/miss topology. The finite colored hexagonal union is retained
sample for sample; no full-plane state convergence is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSRoom
open Set Filter TopologicalSpace MeasureTheory GPSMarks GPSPlane GPSBoundary
open scoped ENNReal Topology
abbrev DTest (m:ℕ):= {F:BoundaryTest GPSPlane.Plane // range F.raw.val ⊆ Metric.ball 0 (m:ℝ)}
def roomOrder (m:ℕ)(a b:DTest m):Prop:=
 (a,b)∈interior {p:DTest m×DTest m|GPSQuad.embeddedOrder p.1.val.raw p.2.val.raw}
theorem roomOrder_open (m:ℕ):IsOpen {p:DTest m×DTest m|roomOrder m p.1 p.2}:=isOpen_interior
abbrev Raw (m:ℕ):= GPSHereditary.State (roomOrder m)
abbrev Room (m:ℕ):=GPSHereditary.State (GPSHereditary.quotientOrder (roomOrder m) (roomOrder_open m))
def toRoom (m:ℕ) : Raw m ≃ₜ Room m := GPSHereditary.separatedStateHomeomorph (r:=roomOrder m) (roomOrder_open m)
instance (m:ℕ):MeasurableSpace (Room m):=borel _
instance (m:ℕ):BorelSpace (Room m):=⟨rfl⟩
def roomRead (m n:ℕ)(w:Config):Raw m where
 crossed:={F | GPSQuad.embeddedCrossed (GPSQuad.tiles (tile (n+1:ℕ)) w) F.val.raw}
 closed:=(GPSBoundary.closed_boundary_coloring (Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv)
    ((exact_local_tiles (R:=((n+1:ℕ):ℝ)) (by exact_mod_cast Nat.zero_lt_succ n)).closed_tiles w)).preimage continuous_subtype_val
 lower:=fun h c=>(interior_subset h : GPSQuad.embeddedOrder _ _) _ c
theorem roomRead_continuous (m n:ℕ):Continuous (roomRead m n):=
 GPSQuad.continuous_any_physical_record (exact_local_tiles (R:=((n+1:ℕ):ℝ)) (by exact_mod_cast Nat.zero_lt_succ n))
   (fun F:DTest m=>F.val.raw) (roomRead m n) (fun _ _=>Iff.rfl)
def roomLaw (q:ℕ→Bias)(m n:ℕ):ProbabilityMeasure (Room m):=
 ProbabilityMeasure.map (⟨siteLaw (q n),inferInstance⟩:ProbabilityMeasure Config) (fun w=>(toRoom m) (roomRead m n w))
def bit {m:ℕ}(F:DTest m):Set (Room m):={s|F∈((toRoom m).symm s).crossed}
theorem bit_closed {m:ℕ}(F:DTest m):IsClosed (bit F):=by
 have md:=GPSHereditary.isOpen_miss (r:=roomOrder m) F
 have c:IsClosed {s:Raw m|F∈s.crossed}:=by
   simpa only [GPSHereditary.miss,Set.compl_ofPred,not_not] using md.isClosed_compl
 exact c.preimage (toRoom m).symm.continuous
theorem bit_matches_chart {m n:ℕ} (q:GPSQuad.Quad GPSPlane.Plane)(ins:range (GPSQuad.embeddedTest q).val ⊆ Metric.ball 0 (m:ℝ))
 (w:Config): (toRoom m) (roomRead m n w)∈bit (⟨fromChart q,ins⟩:DTest m) ↔
  GPSQuad.crossed (⋃ z∈openSites w,tile (n+1:ℕ) z) q:=by
 change (⟨fromChart q,ins⟩:DTest m)∈((toRoom m).symm ((toRoom m) (roomRead m n w))).crossed ↔ _
 rw [(toRoom m).symm_apply_apply]
 exact GPSQuad.embeddedCrossed_chart _ _
#print axioms bit_closed
#print axioms bit_matches_chart
end KiwiLean.R404.Triangular.GPSRoom


