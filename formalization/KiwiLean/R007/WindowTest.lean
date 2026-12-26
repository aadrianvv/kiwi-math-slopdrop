import KiwiLean.R007.ProbeTest

/-! # Tests on disjoint windows of independent signs -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT
open scoped Classical

abbrev Reads {d : ℕ} (D : ℕ) (E : Bits d → Prop) := Probe.Reads Fin.val D E
abbrev Test (n : ℕ) := atArea n → Bits n.sqrt → Prop
def testCount {n : ℕ} (E : Test n) := ∑ u, ∑ b, yes (E u b)
def totalCount (n : ℕ) := partCount n * 2^n.sqrt
def passes {n : ℕ} (w : ℕ → ℝ) (L : ℝ) (u : atArea n) (b : Bits n.sqrt) :=
  -L ≤ bitSum (steps u w) b

theorem reads_passes {n D k R : ℕ} {L : ℝ} (u : atArea n) :
    Reads R (passes (windowW D k R) L u) := by
  exact Probe.reads_passes Fin.val (fun u i => (weightedStep u i:ℝ)) u

theorem test_contraction {n D k R : ℕ} {L : ℝ} (hl : 0 < L)
    {E : Test n} (he : ∀ u, Reads D (E u)) :
    testCount (fun u b => E u b ∧ passes (windowW D k R) L u b) ≤
      23/24 * testCount E + (∑ u : atArea n, yes (underpowered (windowW D k R) L u)) * 2^n.sqrt := by
  exact Probe.test_contraction Fin.val (fun u i => (weightedStep u i:ℝ)) hl he

def survives {n : ℕ} (u : atArea n) (b : Bits n.sqrt) :=
  gapTests (fun _ => 0) (scramble b u).val

theorem survives_nonneg {n : ℕ} {u : atArea n} {b : Bits n.sqrt} (h : survives u b) (k : ℕ) :
    0 ≤ bitSum (steps u (cutW k)) b := by
  let v := (scramble b u).val
  have ha (x : Fin v.d → ℕ) : cappedMass (min k v.d) x = cappedMass k x := by
    unfold cappedMass
    apply sum_congr rfl
    intro i _
    rw [min_assoc,min_eq_right (show i.val+1 ≤ v.d from i.isLt)]
  have he : cappedMass k v.counts.1 ≤ cappedMass k v.counts.2 := by
    simpa only [ha,Nat.add_zero] using h (min k v.d) (min_le_right ..)
  have hw := weighted_cuts u b k
  dsimp only at hw
  have hx : 0 ≤ (cappedMass k v.counts.2:ℝ) - cappedMass k v.counts.1 :=
    sub_nonneg.mpr (Nat.cast_le.mpr he)
  rw [hw] at hx
  simpa only [bitSum,steps,cutW,signStep,apply_ite Int.cast,Int.cast_neg,mul_ite,mul_neg] using hx

theorem missed_sq {n D k R : ℕ} {L : ℝ} (hl : 0 < L) :
    L^2 * testCount (n:=n) (fun u b => survives u b ∧ ¬passes (windowW D k R) L u b) ≤
      (2:ℝ)^n.sqrt * ∑ u : atArea n, ∑ i, steps u (fun i => cutW k i - windowW D k R i) i ^ 2 := by
  exact Probe.missed_sq (k:=k) Fin.val (fun u i => (weightedStep u i:ℝ)) hl
    (fun _ _ h => survives_nonneg h k)

#print axioms test_contraction
#print axioms missed_sq
end KiwiLean.R007.Switch
