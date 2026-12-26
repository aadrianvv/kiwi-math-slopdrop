import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Tactic

/-! The Durfee side, genuine right/bottom diagrams and conjugation, on the
same finite Young diagrams and fixed-size partitions used by Mathlib. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram

private theorem missesDiag (μ : YoungDiagram) : ∃ k : ℕ, (k,k) ∉ μ := by
  obtain ⟨k,h⟩ := μ.exists_notMem_row 0
  exact ⟨k,fun hk => h (μ.up_left_mem (Nat.zero_le k) le_rfl hk)⟩

/-- Side of the largest square contained in the diagram; the coordinates are zero-based. -/
def side (μ : YoungDiagram) : ℕ := Nat.find (missesDiag μ)
theorem side_missing (μ : YoungDiagram) : (side μ,side μ) ∉ μ := Nat.find_spec (missesDiag μ)
theorem diagonal_iff (μ : YoungDiagram) (k : ℕ) : (k,k) ∈ μ ↔ k < side μ := by
  constructor
  · intro hk
    by_contra! h
    exact side_missing μ (μ.up_left_mem h h hk)
  · intro h
    exact not_not.mp (Nat.find_min (missesDiag μ) h)

theorem square_mem (μ : YoungDiagram) {i j : ℕ} (hi : i<side μ) (hj : j<side μ) : (i,j)∈μ :=
  μ.up_left_mem (le_max_left i j) (le_max_right i j)
    ((diagonal_iff μ _).2 (max_lt hi hj))

theorem below_or_right (μ : YoungDiagram) {i j : ℕ} (h : (i,j)∈μ) :
    i<side μ ∨ j<side μ := by
  by_contra! e
  exact side_missing μ (μ.up_left_mem e.1 e.2 h)

@[simp] theorem side_transpose (μ : YoungDiagram) : side μ.transpose=side μ := by
  apply Nat.le_antisymm
  · by_contra! h
    have H := (diagonal_iff μ.transpose _).2 h
    exact side_missing μ (by simpa using H)
  · by_contra! h
    have H := (diagonal_iff μ _).2 h
    exact side_missing μ.transpose (by simpa using H)

theorem side_of_partition_conjugate {n : ℕ} (p : Nat.Partition n) :
    side (ofPartition p.conjugate)=side (ofPartition p) := by
  simp [Nat.Partition.conjugate]

/-- Delete the first d columns and left-justify the remaining cells. -/
def strip (μ : YoungDiagram) (d : ℕ) : YoungDiagram where
  cells := μ.cells.filter (fun z => (z.1,d+z.2) ∈ μ)
  isLowerSet := by
    rintro ⟨u,v⟩ ⟨i,j⟩ ⟨pi,pj⟩ h
    change (u,v)∈μ.cells.filter (fun z : ℕ×ℕ => (z.1,d+z.2) ∈ μ) at h
    change (i,j)∈μ.cells.filter (fun z : ℕ×ℕ => (z.1,d+z.2) ∈ μ)
    obtain ⟨_,H⟩ := Finset.mem_filter.mp h
    apply Finset.mem_filter.mpr
    have HH := μ.up_left_mem pi (Nat.add_le_add_left pj d) H
    exact ⟨μ.up_left_mem le_rfl (Nat.le_add_left _ _) HH,HH⟩

@[simp] theorem strip_mem (μ : YoungDiagram) (d i j : ℕ) :
    (i,j)∈strip μ d ↔ (i,d+j)∈μ := by
  change (i,j)∈μ.cells.filter (fun z : ℕ×ℕ => (z.1,d+z.2) ∈ μ) ↔ _
  rw [Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨μ.up_left_mem le_rfl (Nat.le_add_left _ _) h,h⟩⟩

/-- The diagram representing multiplicities on one side of the Durfee square. -/
def Thin (d : ℕ) := {μ : YoungDiagram // ∀ i j, (i,j) ∈ μ → i<d}

def arm (μ : YoungDiagram) (d : ℕ) (no : (d,d)∉μ) : Thin d :=
  ⟨strip μ d,by
    intro i j h
    by_contra! e
    exact no (μ.up_left_mem e (Nat.le_add_right _ _) ((strip_mem _ _ _ _).1 h))⟩

#print axioms diagonal_iff
#print axioms below_or_right
#print axioms side_of_partition_conjugate
#print axioms strip_mem
end KiwiLean.R007
