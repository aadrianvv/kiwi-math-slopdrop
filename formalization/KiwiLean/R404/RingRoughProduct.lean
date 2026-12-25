import KiwiLean.R404.RingRoughCountable
import KiwiLean.R404.AmplitudeAnnularTests

/-! The denominator of the negative snapshot test is exactly a power
of the scalar probability of one centred conditioning event, eventually
on the genuine meshes and for the moving sample positions. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology Classical

theorem origin_singleton (R : ℝ) (s : ℕ) : Rim.rings R s {0} = Rim.radial R s := by
  ext ω
  have eq : shiftConfig 0 ω = ω := by funext x; simp [shiftConfig]
  simp [Rim.rings,eq]

theorem separated_ring_product {R : ℝ} {L : ℕ} (size : 2*(R+2) ≤ L)
    (s : ℕ) (A : Finset Site) (sep : Spaced A (2*L+1)) :
    Bridge.mass (Rim.rings R s A) = Bridge.mass (Rim.rings R s {0}) ^ A.card := by
  rw [origin_singleton]
  have read := Pointed.origin_ring_reads R s
  rw [origin_singleton] at read
  have moved (i : Site) : ReadsColors (boxAround i L) (shiftConfig i ⁻¹' Rim.radial R s) := by
    intro ω ν eq
    apply read
    intro x hx
    have low : (siteRadius x:ℝ) ≤ L := (latticeRadius_le_twice_euclidean x).trans (by
      linarith only [size,show euclideanRadius x < R+2 from hx])
    apply eq
    rw [boxAround,mem_ofPred_eq,origin_dist_moved]
    exact mem_boxAround_zero.mpr (Nat.cast_le.mp low)
  induction A using Finset.induction_on with
  | empty => simp [Rim.rings,Bridge.mass]
  | @insert i A hi ih =>
    have prev : Spaced A (2*L+1) := fun j hj k hk => sep j (Finset.mem_insert_of_mem hj)
      k (Finset.mem_insert_of_mem hk)
    have off : Disjoint (boxAround i L) (disks L A) := by
      apply disjoint_left.mpr
      intro p hp hx
      obtain ⟨j,hj,b⟩ := mem_iUnion₂.mp hx
      have ne : i ≠ j := by rintro rfl; contradiction
      have far := sep i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) ne
      have tri := latticeDist_triangle i p j
      rw [latticeDist_comm p j] at tri
      have a : latticeDist i p ≤ L := hp
      have c : latticeDist j p ≤ L := b
      omega
    have eq : Rim.rings R s (insert i A) = (shiftConfig i ⁻¹' Rim.radial R s) ∩ Rim.rings R s A := by
      ext; simp [Rim.rings]
    have fin : (disks L A).Finite := A.finite_toSet.biUnion fun _ _ => finite_boxAround _ _
    have reads : ReadsColors (disks L A) (Rim.rings R s A) := by
      intro ω ν e
      exact forall₂_congr fun j hj => moved j (e.mono (fun x hx => mem_iUnion₂.mpr ⟨j,hj,hx⟩))
    have price : Bridge.mass (shiftConfig i ⁻¹' Rim.radial R s) = Bridge.mass (Rim.radial R s) :=
      (measurePreserving_shiftConfig half i).measureReal_preimage
        (read.measurableSet (finite_euclideanDisk _)).nullMeasurableSet
    rw [eq,Bridge.independent (finite_boxAround ..) fin off (moved i) reads,price,ih prev,
      Finset.card_insert_of_notMem hi,pow_succ,mul_comm]

def tupleRings {k : ℕ} (γ ρ η : ℝ) (y : Tuple k) (n : ℕ) :=
  Rim.rings (ρ*meshRadius n) ⌊η*meshRadius n⌋₊ (Finset.univ.image (points γ n y))

theorem tuple_ring_product {k : ℕ} {γ ρ : ℝ} (gp : 0 < γ) (pos : 0 < ρ)
    {y : Tuple k} (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b)) (η : ℝ) :
    ∀ᶠ n in atTop, Bridge.mass (tupleRings γ ρ η y n) =
      Bridge.mass (Rim.rings (ρ*meshRadius n) ⌊η*meshRadius n⌋₊ {0}) ^ k := by
  have apart (a b : Fin k) : ∀ᶠ i in atTop, a ≠ b → points γ i y a ≠ points γ i y b := by
    by_cases ne : a = b
    · exact Eventually.of_forall fun _ h => (h ne).elim
    filter_upwards [(dist_limit gp y a b).eventually_const_lt (dist ne)] with i hi
    intro _ eq
    rw [eq,latticeDist_self,Nat.cast_zero,zero_div] at hi
    linarith only [hi,pos]
  filter_upwards [separated_disks gp pos dist,mesh_big.eventually (eventually_ge_atTop (5/ρ)),
    eventually_all.mpr fun a => eventually_all.mpr (apart a)] with n sep lo allPairs
  have inj : Function.Injective (points γ n y) := fun a b eq => by_contra fun ne => allPairs a b ne eq
  have large : 5 ≤ ρ*meshRadius n := by rw [mul_comm]; exact (div_le_iff₀ pos).mp lo
  have sides : 2*(ρ*meshRadius n+2) ≤ (↑⌊3*ρ*meshRadius n⌋₊:ℝ) := by
    linarith only [large,Nat.lt_floor_add_one (3*ρ*meshRadius n)]
  unfold tupleRings
  rw [separated_ring_product sides _ _ sep,Finset.card_image_of_injective _ inj]
  simp

#print axioms tuple_ring_product
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
