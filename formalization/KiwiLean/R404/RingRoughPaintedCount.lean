import KiwiLean.R404.RingRoughColorAverage

/-! No microscopic colour needs to be coupled across scales. At each
colour assignment only single padded crossings and individual spanning
component counts on the deterministically painted sample are observed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

def tuplePaint {k : ℕ} (γ δ : ℝ) (y : Tuple k) (σ : Fin k → Bool) (n : ℕ) :=
  taggedPaint (points γ n y) ⌊δ*meshRadius n⌋₊ σ

def singleGuard {k : ℕ} (γ δ p : ℝ) (B : Finset Site) (y : Tuple k) (σ : Fin k → Bool)
    (i : Index) (n : ℕ) :=
  tuplePaint γ δ y σ n ⁻¹' guard {i} B γ p n

def singleSpan {k : ℕ} (e γ δ : ℝ) (y : Tuple k) (σ : Fin k → Bool) (j : Fin k) (n : ℕ) :=
  {ω | spans ⌊δ*meshRadius n⌋₊ (microRadius e (meshRadius n))
    (shiftConfig (points γ n y j) (tuplePaint γ δ y σ n ω))}

def paintedCount {k : ℕ} (e γ δ : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (p : ℝ) (σ : Fin k → Bool) (n : ℕ) :=
  let R := meshRadius n
  let A := Finset.univ.image (points γ n y)
  tuplePaint γ δ y σ n ⁻¹' (guard S B γ p n ∩ crossings A ⌊δ*R⌋₊ (microRadius e R))

theorem painted_count_split {k : ℕ} (e γ δ : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (p : ℝ) (σ : Fin k → Bool) (n : ℕ) :
    paintedCount e γ δ S B y p σ n =
      {ω | ∀ i : S, ω ∈ singleGuard γ δ p B y σ i n} ∩
        {ω | ∀ j : Fin k, ω ∈ singleSpan e γ δ y σ j n} := by
  ext ω
  simp [paintedCount,guard,simultaneous,crossings,singleGuard,singleSpan]

theorem tuple_average {k : ℕ} {γ ρ : ℝ} (gp : 0 < γ) (pos : 0 < ρ)
    {y : Tuple k} (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    (η e δ : ℝ) (S : Finset Index) (B : Finset Site) (p : ℝ) :
    ∀ᶠ n in atTop, jointCount e γ ρ δ η S B y p n =
      (1/2:ℝ)^k * ∑ σ : Fin k → Bool, Bridge.mass
        (tupleRings γ ρ η y n ∩ paintedCount e γ δ S B y p σ n) := by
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
  let A := Finset.univ.image (points γ n y)
  let t := microRadius e (meshRadius n)
  have fin : (disks t A).Finite := A.finite_toSet.biUnion fun _ _ => finite_boxAround _ _
  exact center_average inj (mul_pos pos (mesh_pos n)) sides sep _ _
    ((touch S p n).finite_toSet.union fin) (before_paint_reads ..)

#print axioms painted_count_split
#print axioms tuple_average
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
