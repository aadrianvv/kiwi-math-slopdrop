import KiwiLean.R404.Dec26PhysicalTileListing
import KiwiLean.R404.Dec26IntegerRoomScaling
import KiwiLean.R404.TriangularCylinderHarris

/-! A microscopic padded red list is not an assumed random variable:
a finite board admits a deterministic measurable enumeration of its
actual full-hex components. The count estimate applies to every order.
The arbitrary canonical choice here is not a claim about CCK's ordering. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory Metric TopologicalSpace RimRead.CCKRoom KiwiLean.R404.GPSRoom
open scoped ENNReal Topology Classical
abbrev PointCloud := NonemptyCompacts (ℝ×ℝ)
local instance coordMeas : MeasurableSpace PointCloud := borel _
local instance coordBorel : BorelSpace PointCloud := ⟨rfl⟩

def chosenFinite (A:CartesianEnsemble) (ha:A.carrier.Finite) : FiniteListing A := by
  letI : Fintype A := ha.fintype
  exact ⟨_,(Fintype.equivFin A).symm⟩

def serialRead (A:CartesianEnsemble) (j:ℕ) : PointCloud :=
  if h:A.carrier.Finite then (chosenFinite A h).padded cckPad j else cckPad

theorem finite_full_list {R:ℝ} (p:0<R) (W:Set Site) (fin:W.Finite) (d:ℝ) :
    (realTileBag p W fin d).carrier.Finite := by
  have few : {i|tileSelected (cartTile R) W d i}.Finite := fin.subset fun _ h=>h.1
  let _ : Finite {i//tileSelected (cartTile R) W d i} := few.to_subtype
  exact Set.finite_range _

theorem chosen_length (A:CartesianEnsemble)(ha:A.carrier.Finite) :
    (chosenFinite A ha).length=A.carrier.ncard := by
  have eq := Nat.card_congr (chosenFinite A ha).enum
  rw [← Nat.card_coe_set_eq A.carrier]
  change (chosenFinite A ha).length=Nat.card ↥A
  simpa only [Nat.card_fin] using eq

def rawRedBag (n:ℕ)(V:Set Site)(fin:V.Finite)(d:ℝ)(w:Config):CartesianEnsemble :=
  realTileBag (mesh_pos n) (openSites w∩V) (fin.subset inter_subset_right) d

theorem serial_off (n:ℕ)(V:Set Site)(fin:V.Finite)(d:ℝ)(w:Config){j:ℕ}
    (cut:(rawRedBag n V fin d w).carrier.ncard≤j) : serialRead (rawRedBag n V fin d w) j=cckPad := by
  let A:=rawRedBag n V fin d w
  have h : A.carrier.Finite := finite_full_list (mesh_pos n) (openSites w∩V) (fin.subset inter_subset_right) d
  change serialRead A j=_
  unfold serialRead
  rw [dite_eq_left h]
  have no : ¬ j<(chosenFinite A h).length := by rw [chosen_length]; exact not_lt_of_ge (show A.carrier.ncard≤j from cut)
  simp only [FiniteListing.padded,no,dite_false]

theorem serial_on_or_pad (n:ℕ)(V:Set Site)(fin:V.Finite)(d:ℝ)(w:Config)(j:ℕ):
    serialRead (rawRedBag n V fin d w) j=cckPad ∨ serialRead (rawRedBag n V fin d w) j ∈ rawRedBag n V fin d w := by
  let A:=rawRedBag n V fin d w
  have h : A.carrier.Finite := finite_full_list (mesh_pos n) (openSites w∩V) (fin.subset inter_subset_right) d
  change serialRead A j=_ ∨ serialRead A j∈A
  unfold serialRead
  rw [dite_eq_left h]
  by_cases use : j < (chosenFinite A h).length
  · right; simp only [FiniteListing.padded,use,dite_true]
    exact ((chosenFinite A h).enum ⟨j,use⟩).property
  · left; simp only [FiniteListing.padded,use,dite_false]

theorem serial_read_measurable (n:ℕ)(V:Set Site)(fin:V.Finite)(d:ℝ)(j:ℕ):
    Measurable fun w:Config => serialRead (rawRedBag n V fin d w) j := by
  intro T _
  apply ReadsColors.measurableSet (S:=V) _ fin
  intro w v eq
  have same: openSites w∩V=openSites v∩V := by
    ext z; by_cases hz:z∈V
    · simp [openSites,hz,eq hz]
    · simp [hz]
  have bags : rawRedBag n V fin d w=rawRedBag n V fin d v := by
    unfold rawRedBag
    congr 1
  change serialRead _ j∈T ↔ serialRead _ j∈T
  rw [bags]

def trueRedSequence (n:ℕ)(V:Set Site)(fin:V.Finite)(d:ℝ)(w:Config):ℕ→PointCloud :=
  fun j=>serialRead (rawRedBag n V fin d w) j

theorem measurable_true_list (n:ℕ)(V:Set Site)(fin:V.Finite)(d:ℝ) :
    Measurable (trueRedSequence n V fin d) :=
  Measurable.of_eval (serial_read_measurable n V fin d)

#print axioms serial_off
#print axioms measurable_true_list
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end


