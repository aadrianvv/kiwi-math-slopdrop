import KiwiLean.R007.ExactFirstSeed
import KiwiLean.R007.PairCommonCut

/-! Exact two-partition common-size smoothing. After fixing all remaining
coordinates (and one total per size-one pair), all row and reversed-column
tests, even at *unequal* Durfee sides, reduce to one threshold for a sum
of two independent discrete uniforms. No opposite-wing independence
is asserted after imposing a test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Seed
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

theorem place_caps {d : ℕ} (p : 0 < d) (v : ArrayPair d) (B : ℕ) (j : Fin (B+1)) (k : ℕ) :
    cappedMass (k+1) (place p v B j).1 = cappedMass (k+1) v.1 + (B-j.val) ∧
    cappedMass (k+1) (place p v B j).2 = cappedMass (k+1) v.2 + j.val := by
  unfold place cappedMass
  rw [weighted_inc,weighted_inc]
  simp

def pairDeficit {d e : ℕ} (x : ArrayPair d) (y : ArrayPair e) (B C : ℕ) : ℕ :=
  (range (min d e)).sup (fun i => max
    ((i+1)*e+cappedMass (i+1) y.1+C-((i+1)*d+cappedMass (i+1) x.1))
    ((i+1)*d+cappedMass (i+1) x.2+B-((i+1)*e+cappedMass (i+1) y.2)))

theorem pair_pass_iff {d e : ℕ} (pd : 0 < d) (pe : 0 < e) (x : ArrayPair d) (y : ArrayPair e)
    (B C : ℕ) (j : Fin (B+1)) (l : Fin (C+1))
    (h : sizeOfArrays d x+B = sizeOfArrays e y+C) :
    Dominates (DurfeeCode.mk d (place pd x B j)).shape (DurfeeCode.mk e (place pe y C l)).shape ↔
      pairDeficit x y B C ≤ B-j.val+l.val := by
  rw [pair_common_capped _ _ (by simpa only [place_area] using h : sizeOfArrays d (place pd x B j) =
    sizeOfArrays e (place pe y C l))]
  rw [pairDeficit,Finset.sup_le_iff]
  have J := j.isLt
  have L := l.isLt
  constructor
  · rintro ⟨A,D⟩ i hi
    have I : i+1 ≤ min d e := mem_range.mp hi
    have a := A (i+1) I
    have b := D (i+1) I
    rw [(place_caps _ _ _ _ i).1,(place_caps _ _ _ _ i).1] at a
    rw [(place_caps _ _ _ _ i).2,(place_caps _ _ _ _ i).2] at b
    omega
  · intro hm
    constructor <;> intro k hk <;> cases k with
    | zero => simp [cappedMass]
    | succ k =>
      have A := hm k (mem_range.mpr hk)
      simp only [max_le_iff] at A
      first
      | rw [(place_caps _ _ _ _ k).1,(place_caps _ _ _ _ k).1]; omega
      | rw [(place_caps _ _ _ _ k).2,(place_caps _ _ _ _ k).2]; omega

/-- Literal probability under the two independent conditional slice laws. -/
theorem pair_exact_threshold {d e : ℕ} (pd : 0 < d) (pe : 0 < e) (q : Tilt)
    (x : ArrayPair d) (y : ArrayPair e) (B C : ℕ)
    (h : sizeOfArrays d x+B = sizeOfArrays e y+C) :
    (cond (pairLaw q d) (Set.range (place pd x B))).prod
        (cond (pairLaw q e) (Set.range (place pe y C)))
        {z | Dominates (DurfeeCode.mk d z.1).shape (DurfeeCode.mk e z.2).shape} =
      (uniformOn (Set.univ : Set (Fin (B+1)))).prod
        (uniformOn (Set.univ : Set (Fin (C+1)))) {u | pairDeficit x y B C ≤ B-u.1.val+u.2.val} := by
  rw [seed_law,seed_law,Measure.map_prod_map _ _ (measurable_of_countable _)
    (measurable_of_countable _),Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  apply congrArg (fun S : Set (Fin (B+1) × Fin (C+1)) =>
    ((uniformOn (Set.univ : Set (Fin (B+1)))).prod (uniformOn (Set.univ : Set (Fin (C+1))))) S)
  ext z
  exact pair_pass_iff pd pe x y B C z.1 z.2 h

#print axioms pair_exact_threshold
end KiwiLean.R007.Switch.Seed
