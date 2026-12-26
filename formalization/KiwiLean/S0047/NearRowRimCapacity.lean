import KiwiLean.S0047.NearRowLongCycle
import Mathlib.Algebra.Order.Group.Int.Sum
import Mathlib.Algebra.BigOperators.Intervals

/-! Simultaneously moving all available beads bounds the number of literal Murnaghan–Nakayama
children of a fixed size. This is a counting bound on the actual rim endpoints, not an assumed
abacus equivalence. Beads may come from overlapping drawn border strips. -/
namespace KiwiLean.S0047.NearRow
open Finset YoungDiagram
noncomputable section

private def bead (μ : YoungDiagram) (i : ℕ) : ℤ :=
  (μ.rowLen i : ℤ) + (μ.colLen 0 - 1 - i : ℕ)

private theorem bead_decreasing {μ : YoungDiagram} {i j : ℕ} (ij : i<j) (jb : j<μ.colLen 0) :
    bead μ j < bead μ i := by
  have W:=μ.rowLen_anti i j ij.le
  unfold bead
  omega

private theorem drop_empty {μ : YoungDiagram} {r : ℕ} {a b : ℕ}
    (H : (a,b) ∈ endPairs μ.rowLens r) :
    0 ≤ bead μ a-r ∧ ∀ j<μ.colLen 0,bead μ a-r ≠ bead μ j := by
  have ed : rimEndpoint μ.rowLens r a b := (mem_filter.mp H).2
  have h : b<μ.colLen 0 := by
    simpa only [length_rowLens] using (mem_range.mp (mem_product.mp (mem_filter.mp H).1).2 : b<μ.rowLens.length)
  simp only [rimEndpoint,readRow_rowLens] at ed
  constructor
  · unfold bead;omega
  · intro j jb
    by_cases small : j≤b
    · have R:=μ.rowLen_anti j b small
      unfold bead;omega
    · have R:=μ.rowLen_anti (b+1) j (by omega)
      unfold bead;omega

/-- The number of size-r choices, times r, never exceeds the area. -/
theorem actual_rim_capacity (μ : YoungDiagram) (r : ℕ) :
    (endPairs μ.rowLens r).card*r≤μ.card := by
  classical
  let E:=endPairs μ.rowLens r
  let s:=E.image Prod.fst
  let h:=μ.colLen 0
  let moved (i : ℕ) := if i∈s then bead μ i-r else bead μ i
  have inj : Set.InjOn Prod.fst (E:Set (ℕ×ℕ)) := by
    rintro ⟨a,b⟩ h1 ⟨c,d⟩ h2 ee
    change a=c at ee
    subst c
    exact Prod.ext rfl (rimEndpoint_unique μ (mem_filter.mp h1).2 (mem_filter.mp h2).2)
  have cs : s.card=E.card := Finset.card_image_of_injOn inj
  have sr : s⊆range h := by
    intro j hj
    obtain ⟨⟨a,b⟩,hz,rfl⟩:=mem_image.mp hj
    simpa only [h,length_rowLens] using (mem_product.mp (mem_filter.mp hz).1).1
  have gap (i : ℕ) (hi : i∈s) :
      0≤bead μ i-r ∧ ∀ j<h,bead μ i-r≠bead μ j := by
    obtain ⟨⟨a,b⟩,hz,rfl⟩:=mem_image.mp hi
    exact drop_empty hz
  have bi (i j : ℕ) (hi : i<h) (hj : j<h) (eq : bead μ i=bead μ j) : i=j := by
    rcases lt_trichotomy i j with ij|ij|ij
    · exact False.elim ((bead_decreasing ij hj).ne eq.symm)
    · exact ij
    · exact False.elim ((bead_decreasing ij hi).ne eq)
  have mono : Set.InjOn moved (range h : Set ℕ) := by
    intro i hi j hj eq
    have hb :=mem_range.mp hi
    have jb :=mem_range.mp hj
    by_cases x : i∈s <;> by_cases y : j∈s <;> simp only [moved,x,y,ite_true,ite_false] at eq
    · exact bi i j hb jb (by omega)
    · exact False.elim ((gap i x).2 j jb eq)
    · exact False.elim ((gap j y).2 i hb eq.symm)
    · exact bi i j hb jb eq
  have nonneg (x : ℤ) (hx : x∈(range h).image moved) : 0≤x := by
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    unfold moved
    split
    · next hs=>exact (gap i hs).1
    · unfold bead;positivity
  have lower:=Finset.sum_range_le_sum (c:=(0:ℤ)) nonneg
  rw [card_image_of_injOn mono,card_range,sum_image mono] at lower
  simp only [zero_add] at lower
  have bill : (∑i∈range h, (moved i+(if i∈s then (r:ℤ) else 0))) =
      ∑i∈range h,bead μ i := by
    apply sum_congr rfl;intro i _;by_cases hi : i∈s <;> simp [moved,hi]
  rw [sum_add_distrib,Finset.sum_ite_mem,inter_eq_right.mpr sr,sum_const,nsmul_eq_mul] at bill
  have area : (∑i∈range h,(μ.rowLen i:ℤ))=(μ.card:ℤ) := by
    exact_mod_cast (card_eq_sum_range_rowLen μ (N:=h) (by rfl)).symm
  have total : (∑i∈range h,bead μ i)=(μ.card:ℤ)+∑i∈range h,(i:ℤ) := by
    unfold bead
    rw [sum_add_distrib,area]
    exact congrArg (((μ.card:ℤ))+·) (Finset.sum_range_reflect (fun j=>(j:ℤ)) h)
  rw [total,cs] at bill
  change E.card*r≤μ.card
  exact_mod_cast (by linarith only [bill,lower] : (E.card:ℤ)*(r:ℤ)≤μ.card)

#print axioms actual_rim_capacity
end
end KiwiLean.S0047.NearRow
