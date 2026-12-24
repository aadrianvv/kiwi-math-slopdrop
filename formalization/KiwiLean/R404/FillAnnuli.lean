import KiwiLean.R404.FillPaint
import KiwiLean.R404.FillRestore

/-! # The joint four-arm event after painting

To inspect one of the marked points, paint all other points first.
Then only the usual free inner square is needed at that point. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {w u v : Config} {i j x y : Site} {r b s t : ℕ} {a : Bool}
variable {W A B : Finset Site} {R γ : ℝ}
open Snapshot

theorem Clean.other (C : Clean A r b s t w) (hi : i ∈ A)
    (miss : i ∉ W) (sub : W ⊆ A) :
    physicalArms i t w ↔ physicalArms i t (coat W r w) := by
  induction W using Finset.induction_on with
  | empty => rw [coat_empty]
  | @insert j W hj ih =>
    obtain ⟨ij,mi⟩ : i ≠ j ∧ i ∉ W := by simpa [not_or] using miss
    obtain ⟨ja,sub⟩ := Finset.insert_subset_iff.mp sub
    have H := C.move ja hj sub
    have d := C.apart j ja i hi ij.symm
    have g := C.gap j ja i hi ij.symm
    exact (ih mi sub).trans ⟨H.other (by omega) g,H.symm.other (by omega) g⟩

theorem Clean.annulus (C : Clean A r b s t w) (hi : i ∈ A) :
    physicalArms i t w ↔ coat A r w ∈ frozen i r t := by
  let W := A.erase i
  have sub : W ⊆ A := Finset.erase_subset _ _
  have miss : i ∉ W := Finset.notMem_erase _ _
  have eq := C.single hi miss sub
  have mono := Nat.lt_of_succ_lt C.bs
  have low := safe_congr eq mono.le (C.low i hi)
  have high := safe_congr eq le_rfl (C.high i hi)
  have arms := (physical_congr (eq.mono sdiff_subset)).mp (C.arms i hi)
  have short := (physical_shift i 0 s (coat W r w)).mp (by simpa only [add_zero] using arms)
  have fixed := frozen_extension C.rb C.bs C.st low high short
  have local_eq : EqOn (coat W r w) (coat A r w) (GPSLocal.band i r t) := by
    have e := C.add hi miss sub
    rw [show insert i W = A from Finset.insert_erase hi] at e
    rw [e]
    exact solid_same.mono (sdiff_subset_compl _ _)
  have free : coat W r w ∈ frozen i r t ↔ coat A r w ∈ frozen i r t :=
    wildcard_local local_eq (fun {_} _ => rfl)
  have shift : coat W r w ∈ frozen i r t ↔ shiftConfig i (coat W r w) ∈ frozen 0 r t := by
    have e := wildcard_shift i 0 r t (coat W r w) (fun _ => false)
    rw [add_zero] at e
    exact e
  rw [C.other hi miss sub,← free,shift,← fixed]
  simpa only [add_zero] using physical_shift i 0 t (coat W r w)

theorem Clean.long (C : Clean A r b s t w) :
    w ∈ hit A t ↔ coat A r w ∈ longEvent r t A :=
  forall₂_congr fun _ hi => C.annulus hi

def colored (A : Finset Site) (r t : ℕ) (S : Finset Index) (B : Finset Site) (γ p : ℝ)
    (n : ℕ) := coat A r ⁻¹' (guard S B γ p n ∩ longEvent r t A)

theorem coat_outside (sep : Spaced A (r+1)) {E : Set Config} {L : Set Site} (fin : L.Finite)
    (read : ReadsColors L E) : Outside A r (coat A r ⁻¹' E) := by
  let D := (L ∩ clear A r) ∪ (A : Set Site)
  refine ⟨D,(fin.inter_of_left _).union A.finite_toSet,?_,?_⟩
  · intro u v eq
    apply read
    intro z hz
    by_cases close : z ∈ clear A r
    · simp only [coat,ite_eq_left close,eq (Or.inl ⟨hz,close⟩)]
    simp only [coat,ite_eq_right close]
    have same : (∃ i ∈ A, z ∈ boxAround i r ∧ u i = true) ↔
        (∃ i ∈ A, z ∈ boxAround i r ∧ v i = true) :=
      by
        apply exists_congr
        intro i
        by_cases hi : i ∈ A
        · rw [eq (x:=i) (Or.inr hi)]
        simp [hi]
    simp only [same]
  intro i hi z hz
  rcases hz with h|h
  · exact Or.inr (Nat.lt_of_not_ge (h.2 i hi))
  exact or_iff_not_imp_left.mpr fun ne => sep i hi z h (Ne.symm ne)

theorem colored_outside (sep : Spaced A (r+1)) (t : ℕ) (S : Finset Index) (B : Finset Site)
    (γ p : ℝ) (n : ℕ) : Outside A r (colored A r t S B γ p n) := by
  have fin : (disks t A).Finite := A.finite_toSet.biUnion fun _ _ => finite_boxAround _ _
  apply coat_outside sep ((touch S p n).finite_toSet.union fin)
  intro w v eq
  apply and_congr
  · apply touch_reads
    intro z hz
    simp only [mask,eq (Or.inl hz)]
  apply forall₂_congr
  intro i hi
  exact wildcard_local (fun {_} hx => eq (Or.inr (mem_iUnion₂.mpr ⟨i,hi,hx.1⟩)))
    (fun {_} _ => rfl)

#print axioms Clean.long
#print axioms colored_outside
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
