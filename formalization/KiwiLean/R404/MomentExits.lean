import KiwiLean.R404.MomentFixed

/-! # Exact factorization through disjoint single-site disk exits -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

open KiwiLean.R398.Arm

def exitAt (R : ℝ) (i : Site) := shiftConfig i ⁻¹' Clock.alternating (Clock.diskExit R)
def exits (R : ℝ) (A : Finset Site) : Set Config := {w | ∀ i ∈ A, w ∈ exitAt R i}
def disks (L : ℕ) (A : Finset Site) : Set Site := ⋃ i ∈ A, boxAround i L

theorem exit_local {R : ℝ} (rp : 0 ≤ R) {L : ℕ} (size : 2*(R+2) ≤ L)
    (i : Site) : Pivotal.ReadsSites (boxAround i L) (exitAt R i) := by
  intro a b same
  change shiftConfig i a ∈ Clock.alternating (Clock.diskExit R) ↔ shiftConfig i b ∈ Clock.alternating (Clock.diskExit R)
  apply Clock.reads_alternating rp (fun _ m => m)
  intro x hx
  have small : euclideanRadius x < R+2 := hx.1
  apply same (i+x)
  have bd := latticeRadius_le_twice_euclidean x
  rw [boxAround,mem_ofPred,latticeDist,add_sub_cancel_left]
  exact_mod_cast (show (siteRadius x:ℝ) ≤ L by linarith only [bd,small,size])

theorem exits_local {R : ℝ} (rp : 0 ≤ R) {L : ℕ} (size : 2*(R+2) ≤ L)
    (A : Finset Site) : Pivotal.ReadsSites (disks L A) (exits R A) := by
  intro a b same
  apply forall₂_congr
  intro i hi
  exact exit_local rp size i a b (fun x hx => same _ (mem_iUnion₂.mpr ⟨i,hi,hx⟩))

theorem exit_price {R : ℝ} (rp : 0 ≤ R) (i : Site) :
    (siteLaw half).real (exitAt R i) = Clock.weight (Clock.diskExit R) := by
  have m : MeasurableSet (Clock.alternating (Clock.diskExit R)) :=
    Clock.measurable_alternating rp (fun _ m => m)
  rw [exitAt,← map_measureReal_apply (measurePreserving_shiftConfig half i).measurable m,
    (measurePreserving_shiftConfig _ _).map_eq]
  rfl

theorem exits_price {R : ℝ} (rp : 0 ≤ R) {L : ℕ} (size : 2*(R+2) ≤ L)
    (A : Finset Site) (sep : Spaced A (2*L+1)) :
    (siteLaw half).real (exits R A) = Clock.weight (Clock.diskExit R) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [exits]
  | @insert i A hi ih =>
    have prev : Spaced A (2*L+1) := fun j hj k hk => sep j (Finset.mem_insert_of_mem hj)
      k (Finset.mem_insert_of_mem hk)
    have off : Disjoint (boxAround i L) (disks L A) := by
      apply disjoint_left.mpr
      intro p hp hx
      obtain ⟨j,hj,b⟩ := mem_iUnion₂.mp hx
      have ne : i ≠ j := by rintro rfl;contradiction
      have far := sep i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) ne
      have tri := latticeDist_triangle i p j
      rw [latticeDist_comm p j] at tri
      have a : latticeDist i p ≤ L := hp
      have c : latticeDist j p ≤ L := b
      omega
    have eq : exits R (insert i A) = exitAt R i ∩ exits R A := by ext;simp [exits]
    have fin : (disks L A).Finite := A.finite_toSet.biUnion fun _ _ => finite_boxAround _ _
    rw [eq,Pivotal.measureReal_inter_of_reads half (finite_boxAround ..) fin off
      (exit_local rp size i) (exits_local rp size A),ih prev,exit_price rp,
      Finset.card_insert_of_notMem hi,pow_succ,mul_comm]

theorem hit_exit {R : ℝ} {t : ℕ} (inside : 2*R ≤ t) (A : Finset Site) :
    hit A t ⊆ exits R A := by
  intro w h i hi
  obtain ⟨T,_⟩ := h i hi
  apply Clock.alternating_mono _ (show shiftConfig i w ∈ Clock.alternating
    {z | latticeDist 0 z = t} from ⟨T⟩)
  intro z hz
  have eq : latticeDist 0 z = t := hz
  rw [latticeDist,sub_zero] at eq
  have bd := latticeRadius_le_twice_euclidean z
  rw [eq] at bd
  exact (show R ≤ euclideanRadius z by linarith only [inside,bd])

#print axioms exits_price
#print axioms hit_exit
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
