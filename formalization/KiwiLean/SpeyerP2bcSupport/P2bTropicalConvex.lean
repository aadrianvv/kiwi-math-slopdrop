module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type*}

def higherCoordinates (M : Matroid E) (w p : E→ℝ) (i : E) : Set E :=
  {j | j∈M.E ∧ p i+w i<p j+w j}

def tropicalLabel (M : Matroid E) (w p : E→ℝ) : Set E :=
  {i | i∈M.E ∧ i∉M.closure (higherCoordinates M w p i)}

def tropicalMinShift (a b : ℝ) (p q : E→ℝ) : E→ℝ :=
  fun i=>min (p i+a) (q i+b)

theorem higher_tropicalMinShift_left (M : Matroid E) (w p q : E→ℝ) (a b : ℝ) {i : E}
    (hi : p i+a≤q i+b) :
    higherCoordinates M w (tropicalMinShift a b p q) i⊆higherCoordinates M w p i := by
  intro j hj
  change j∈M.E ∧ _ at hj ⊢
  refine ⟨hj.1,?_⟩
  have H := hj.2
  change min (p i+a) (q i+b)+w i < min (p j+a) (q j+b)+w j at H
  rw [min_eq_left hi] at H
  have h := min_le_left (p j+a) (q j+b)
  linarith

theorem higher_tropicalMinShift_right (M : Matroid E) (w p q : E→ℝ) (a b : ℝ) {i : E}
    (hi : q i+b≤p i+a) :
    higherCoordinates M w (tropicalMinShift a b p q) i⊆higherCoordinates M w q i := by
  have H := higher_tropicalMinShift_left M w q p b a hi
  have h : tropicalMinShift a b p q=tropicalMinShift b a q p := by funext j; exact min_comm _ _
  rwa [h]

theorem tropicalLabel_inter_subset (M : Matroid E) (w p q : E→ℝ) (a b : ℝ) :
    tropicalLabel M w p∩tropicalLabel M w q⊆tropicalLabel M w (tropicalMinShift a b p q) := by
  intro i hi
  refine ⟨hi.1.1,?_⟩
  intro h
  rcases le_total (p i+a) (q i+b) with hp|hq
  · exact hi.1.2 (M.closure_subset_closure (higher_tropicalMinShift_left M w p q a b hp) h)
  · exact hi.2.2 (M.closure_subset_closure (higher_tropicalMinShift_right M w p q a b hq) h)

theorem tropicalLabel_shift (M : Matroid E) (w p : E→ℝ) (a : ℝ) :
    tropicalLabel M w (fun j=>p j+a)=tropicalLabel M w p := by
  have H (i : E) : higherCoordinates M w (fun j=>p j+a) i=higherCoordinates M w p i := by
    ext j
    simp only [higherCoordinates,mem_ofPred_eq,and_congr_right_iff]
    intro _
    constructor <;> intro H <;> linarith
  ext i
  simp only [tropicalLabel,mem_ofPred_eq,H]

def tropicalFaceRegion (M : Matroid E) (w₁ w₂ : E→ℝ) (S T : Set E) : Set (E→ℝ) :=
  {p | S⊆tropicalLabel M w₁ p ∧ T⊆tropicalLabel M w₂ p}

theorem tropicalFaceRegion_minShift (M : Matroid E) (w₁ w₂ : E→ℝ) (S T : Set E) {p q : E→ℝ}
    (hp : p∈tropicalFaceRegion M w₁ w₂ S T) (hq : q∈tropicalFaceRegion M w₁ w₂ S T) (a b : ℝ) :
    tropicalMinShift a b p q∈tropicalFaceRegion M w₁ w₂ S T :=
  ⟨(subset_inter hp.1 hq.1).trans (tropicalLabel_inter_subset M w₁ p q a b),
    (subset_inter hp.2 hq.2).trans (tropicalLabel_inter_subset M w₂ p q a b)⟩

theorem tropicalFaceRegion_shift (M : Matroid E) (w₁ w₂ : E→ℝ) (S T : Set E) {p : E→ℝ}
    (hp : p∈tropicalFaceRegion M w₁ w₂ S T) (a : ℝ) :
    (fun j=>p j+a)∈tropicalFaceRegion M w₁ w₂ S T := by
  simpa only [tropicalFaceRegion,mem_ofPred_eq,tropicalLabel_shift] using hp

#print axioms tropicalFaceRegion_minShift
end KiwiLean.Speyer.Structure.Penultimate
