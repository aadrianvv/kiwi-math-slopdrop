import KiwiLean.R033.SecondDriftClock
import KiwiLean.R033.EscapeConfig

/-! Shift the actual two-chart polynomial, keeping the original
centered coupling and the same tuple of dyadic marks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem second_raw_wall (F : FBM.{0} (1/2)) {n : ℕ} (even : Even n) {μ : ℝ} (mp : 0 ≤ μ)
    {z : Fin 3 → DyadicWorld F} (good : ∀ u : Fin 3, ∀ i, fullPrimitiveMatch F (2^i) (z u i))
    (pass : physicalDriftWord F n μ z ∈ negativeDegree n) :
    let h := 2*(n/4)
    z ∈ escapeWall F h (fun i t => secondDriftCharge n μ (readNeg i) t +
      ∑ j : KacTag h, 3*originalTagMark F n z j*blockProfile (tagCenter h j i) t) := by
  intro h i t ht
  let rev := readRev i
  let sg := readNeg i
  let R : ℝ := ((2*(n/4):ℕ):ℝ)+2
  have C : middleMark n R (centerOrdering F n z rev) =
      middleMark n R (ordinaryPhysicalStream F (z 2)) := by
    cases rev with
    | false => rfl
    | true => exact middleMark_reflection n R (ordinaryPhysicalStream F (z 2))
  have P := degreeAssembly_four_envelopes F even z good rev sg t
  dsimp only at P
  rw [C] at P
  have B := second_drift_clock even (degreeAssembly F n z) mp (fun x => (pass.2 x).le)
    rev sg ht.1
  have lead {x y a b : ℝ} (p : |x-y| ≤ b) (q : x ≤ a) : y ≤ a+b := by
    linarith only [(abs_le.mp p).1,q]
  let N := prefixCover h
  let A := blockProfile (log ((h:ℝ)+2)) t
  let p := fun j : Fin N => blockProfile (log (actualStart j.val)) t
  have D := raw_tag_sum (originalTagMark F n z) (readRev i) p A (originalTagMark_nonnegative F n z)
    (fun _ => (blockProfile_positive ..).le) (blockProfile_positive ..).le
  have E (j : KacTag h) : rawTagProfile (readRev i) p A j = blockProfile (tagCenter h j i) t := by
    cases j with
    | none => rfl
    | some j => cases j <;> cases u : readRev i <;>
      simp only [rawTagProfile,tagCenter,u,Bool.false_eq_true,ite_true,ite_false,A,p]
  simp_rw [E] at D
  apply (lead P B).trans
  apply add_le_add le_rfl
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  unfold rev
  cases u : readRev i <;> simp only [u,Bool.not_false,Bool.not_true] at D ⊢ <;> exact D

#print axioms second_raw_wall
end KiwiLean.R033
