import KiwiLean.R007.MarkedSwitch
import KiwiLean.R007.AtomicUniform

/-! Exact smoothing of every Durfee cut at the first cell, *after* fixing
the size, side and higher counts. A shared geometric total leaves one
uniform integer coordinate. The entire (possibly jagged) family of
barriers reduces to one explicit integer threshold. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Seed
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

def place {d : ℕ} (p : 0 < d) (v : ArrayPair d) (B : ℕ) (j : Fin (B+1)) : ArrayPair d :=
  (inc ⟨0,p⟩ (B-j.val) v.1, inc ⟨0,p⟩ j.val v.2)

theorem place_injective {d : ℕ} (p : 0 < d) (v : ArrayPair d) (B : ℕ) :
    Function.Injective (place p v B) := by
  intro i j h
  have H := congrArg (fun z : ArrayPair d => z.2 ⟨0,p⟩) h
  apply Fin.ext
  simpa [place,inc] using H

theorem place_mass {d : ℕ} (p : 0 < d) (v : ArrayPair d) (B : ℕ) (j : Fin (B+1)) :
    arrayMass (place p v B j).1 + arrayMass (place p v B j).2 =
    arrayMass v.1 + arrayMass v.2 + B := by
  unfold place arrayMass
  rw [weighted_inc,weighted_inc]
  simp only [Nat.zero_add,one_mul]
  have H := j.isLt
  omega

theorem place_area {d : ℕ} (p : 0 < d) (v : ArrayPair d) (B : ℕ) (j : Fin (B+1)) :
    sizeOfArrays d (place p v B j) = sizeOfArrays d v + B := by
  unfold sizeOfArrays
  have H := place_mass p v B j
  omega

def deficit {d : ℕ} (v : ArrayPair d) (b : ℕ → ℕ) (B : ℕ) :=
  (range d).sup (fun i => (B + cappedMass (i+1) v.1 + b (i+1)) - cappedMass (i+1) v.2)

theorem pass_iff {d : ℕ} (p : 0 < d) (v : ArrayPair d) (b : ℕ → ℕ)
    (b0 : b 0 = 0) (B : ℕ) (j : Fin (B+1)) :
    gapTests b ⟨d,place p v B j⟩ ↔ deficit v b B ≤ 2*j.val := by
  have J := j.isLt
  have H (k : ℕ) :
      cappedMass (k+1) (place p v B j).1 = cappedMass (k+1) v.1 + (B-j.val) ∧
      cappedMass (k+1) (place p v B j).2 = cappedMass (k+1) v.2 + j.val := by
    unfold place cappedMass
    rw [weighted_inc,weighted_inc]
    simp
  rw [deficit,Finset.sup_le_iff]
  constructor
  · intro h i hi
    have I : i+1 ≤ d := mem_range.mp hi
    have e := h (i+1) I
    change cappedMass (i+1) (place p v B j).1 + b (i+1) ≤ cappedMass (i+1) (place p v B j).2 at e
    rw [(H i).1,(H i).2] at e
    omega
  · intro h k hk
    cases k with
    | zero => simp [cappedMass,b0]
    | succ k =>
      change k+1 ≤ d at hk
      have E := h k (mem_range.mpr hk)
      change cappedMass (k+1) (place p v B j).1 + b (k+1) ≤ cappedMass (k+1) (place p v B j).2
      rw [(H k).1,(H k).2]
      omega

/-- This conditional law includes fixing both wings at every higher
cell if the two first entries of v are zero: all B+1 remaining
allocations lie at precisely the same original integer area. -/
theorem seed_law {d : ℕ} (p : 0 < d) (q : Tilt) (v : ArrayPair d) (B : ℕ) :
    cond (pairLaw q d) (Set.range (place p v B)) =
      (uniformOn (Set.univ : Set (Fin (B+1)))).map (place p v B) := by
  rw [map_uniform_range _ (place_injective p v B)]
  let c := (sideFactor q d)^2 * (q:ℝ)^(arrayMass v.1 + arrayMass v.2 + B)
  have hc : 0 < c := mul_pos (sq_pos_of_pos (sideFactor_pos _ _)) (pow_pos q.property.1 _)
  apply cond_constant_atoms _ _ (Set.finite_range _) (ENNReal.ofReal c)
    (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top
  rintro _ ⟨j,rfl⟩
  rw [←ofReal_measureReal (measure_ne_top (pairLaw q d) _),pairLaw_atom,place_mass]

#print axioms pass_iff
#print axioms seed_law
end KiwiLean.R007.Switch.Seed
