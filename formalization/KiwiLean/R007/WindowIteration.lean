import KiwiLean.R007.WindowTest
import KiwiLean.R007.ProbeIteration

/-! # Simultaneous sparse tests for every conjugate-dominated partition

At each stage the next sign test contracts the surviving count by
23/24 up to an additive error. We track discarded valid partitions
separately so these errors only accumulate linearly.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT
open scoped Classical

theorem testCount_true (n : ℕ) : testCount (n:=n) (fun _ _ => True) = totalCount n := by
  simp [testCount,yes,totalCount,Bits]
  simpa using area_count_eq n

theorem totalCount_pos (n : ℕ) : 0 < totalCount n :=
  mul_pos (partCount_pos _) (by positivity)

theorem window_tests {C : ℝ} {n J : ℕ} (hc : 0 < C) (h : PriceAt n C) (hj : 0 < J)
    (m : ℕ) (hd : reach J m ≤ n.sqrt)
    (ht : ((2*reach J m+1+(reach J m+1)*J:ℕ):ℝ) ≤ temperature n) :
    ∃ E : Test n, (∀ u, Reads (reach J m) (E u)) ∧
      (J:ℝ) * testCount E ≤ (J*(23/24:ℝ)^m + m*(3*C*exp 2)) * totalCount n ∧
      (J:ℝ) * testCount (fun u b => survives u b ∧ ¬E u b) ≤
        m*(16*layerSum*C)*totalCount n := by
  have H : Probe.Controlled Fin.val (fun (u : atArea n) i => (weightedStep u i:ℝ)) n C (partCount n) :=
    ⟨area_count_eq _,partCount_pos _,steps_sq hc h,
      fun hj hk hr hd ht hl => weak_count hc h hj hk hr hd ht hl⟩
  exact Probe.window_tests hc H hj m hd ht survives (fun k _ _ _ hs => survives_nonneg hs k)

#print axioms window_tests
end KiwiLean.R007.Switch
