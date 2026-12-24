import KiwiLean.R412.RationalRanges
import KiwiLean.R412.AnchorChain

/-!
# R412: literal greedy selection on a rational pseudometric table

The scan, insertion of the final endpoint and enlargement by
fifty indices use only finite comparisons. The selected subtype
is the same one as in the real signed jump proof.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset

namespace KiwiLean.R412.Bump.Exact
open Threshold Shifts.Exact

variable {X : Type*} {n : ℕ} {D : ℝ}

structure Strip (X : Type*) (n : ℕ) where
  left : X
  site : Fin (n+1) → X
  norm : ℚ
  d : X → X → ℚ
  value : Fin (n+1) → X → ℚ

namespace Strip

structure Models (Q : Strip X n) (C : Chain X n D) : Prop where
  left : Q.left = C.raw.left
  site : Q.site = C.site
  norm : (Q.norm:ℝ) = C.raw.norm
  d : Scores Q.d C.metric
  value : ∀ i x, (Q.value i x:ℝ) = C.raw.value i x

variable (Q : Strip X n)

def scan (ε : ℚ) : List (Fin (n+1)) → Finset (Fin (n+1))
  | [] => ∅
  | i :: l =>
    let S := scan ε l
    if ∀ j ∈ S, ε ≤ Q.d (Q.site i) (Q.site j) then insert i S else S

def owners (ε : ℚ) := insert (Fin.last n) (Q.scan ε (univ.sort (· ≥ ·)))

def chosen (ε : ℚ) := univ.filter fun i : Fin (n+1) =>
  ∃ j ∈ Q.owners ε, |(i.val:ℚ)-j.val| ≤ 50

variable {Q} {C : Chain X n D} (H : Q.Models C)

include H

theorem Models.scan_eq (ε : ℚ) (l : List (Fin (n+1))) :
    Q.scan ε l = scanSites C.metric C.site ε l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [scan,scanSites,ih]
    simp only [H.site]
    have he (j : Fin (n+1)) : ε ≤ Q.d (C.site i) (C.site j) ↔
        (ε:ℝ) ≤ pdist C.metric (C.site i) (C.site j) := by
      rw [← H.d]
      exact_mod_cast Iff.rfl
    simp only [he]
    split <;> rfl

theorem Models.chosen_eq (ε : ℚ) : Q.chosen ε = C.selected ε := by
  have hh (i j : Fin (n+1)) : |(i.val:ℚ)-j.val| ≤ 50 ↔ |(i.val:ℝ)-j.val| ≤ 50 := by
    exact_mod_cast (show (((|(i.val:ℚ)-j.val|:ℚ):ℝ) ≤ (50:ℝ)) ↔ |(i.val:ℝ)-j.val| ≤ 50 by
      push_cast; rfl)
  unfold chosen Chain.selected
  ext i
  constructor
  · intro h
    obtain ⟨hu,j,hj,hij⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hu,j,?_,(hh _ _).mp hij⟩
    rwa [Chain.owners,primaries,← H.scan_eq]
  intro h
  obtain ⟨hu,j,hj,hij⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hu,j,?_,(hh _ _).mpr hij⟩
  rwa [owners,H.scan_eq]

end Strip
end KiwiLean.R412.Bump.Exact
