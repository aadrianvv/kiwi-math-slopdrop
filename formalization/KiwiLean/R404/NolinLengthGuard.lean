import KiwiLean.R404.Dec24NolinBlockDoubling
import KiwiLean.R404.Dec24NolinStripsFromFiniteRSW
import KiwiLean.R404.Dec24FourWordLower
import KiwiLean.R404.Dec23NolinFirstFailure

/-! The two boundary conventions for Nolin's first failed square differ by
two lattice units near criticality. The first-failure estimate on coloured
boards then gives the lower length product for relaxed crossings. -/

noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory KiwiLean.R398.Arm
open scoped Classical

theorem minority_eq_nolin (p : Bias) : minority p = Nolin.minority p := by
  apply Subtype.ext
  rw [Nolin.minority_formula]
  unfold minority
  split_ifs with low
  · rw [abs_of_nonpos (sub_nonpos.mpr low.le)]
    ring
  · rw [unitInterval.coe_symm_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt low))]
    ring

theorem relaxed_square_padded (p : Bias) (n : ℕ) :
    (siteLaw p).real (relaxedHorizontal 0 0 (n+2) (n+2)) =
      (siteLaw p).real (horizontalRect 0 0 n n) := by
  rw [← core_eq (by omega : 2 ≤ n+2), ← core_padded]
  exact le_antisymm (core_lower_translate ..) (measure_core_translate ..)

/-- A positive first failure of the coloured-board test corresponds exactly
to the first failure of the relaxed test, once the one-site board passes. -/
theorem nolinLength_eq_add_two {e : ℝ} {p : Bias} (eh : e < 1/2)
    (near : |(p:ℝ)-1/2| < 1/2-e) (found : ∃ n, Nolin.below e p n) :
    nolinLength e p = Nolin.crossingLength e p + 2 := by
  let A := {k : ℕ | 0 < k ∧ (siteLaw (minority p)).real (relaxedHorizontal 0 0 k k) ≤ e}
  have ok : Nolin.below e p (Nolin.crossingLength e p) := by
    rw [Nolin.crossingLength, dite_eq_left found]
    exact Nat.find_spec found
  have mem : Nolin.crossingLength e p + 2 ∈ A := by
    refine ⟨by omega, ?_⟩
    rw [relaxed_square_padded, minority_eq_nolin]
    exact ok.2
  change sInf A = _
  apply le_antisymm (Nat.sInf_le mem)
  obtain ⟨pos, low⟩ := Nat.sInf_mem (show A.Nonempty from ⟨_,mem⟩)
  change 0 < sInf A at pos
  change (siteLaw (minority p)).real (relaxedHorizontal 0 0 (sInf A) (sInf A)) ≤ e at low
  rw [minority_eq_nolin] at low
  have big : 3 ≤ sInf A := by
    by_contra bad
    rcases (by omega : sInf A = 1 ∨ sInf A = 2) with one | two
    · have un : relaxedHorizontal 0 0 1 1 = univ := by
        apply Set.eq_univ_of_forall
        intro ω
        exact ⟨(0,0),(1,0),rfl,by norm_num,by norm_num,by norm_num,
          Or.inl (Or.inl ⟨by norm_num,rfl⟩)⟩
      rw [one, un, probReal_univ] at low
      linarith
    · have incl : {ω : Config | ω (1,1) = true} ⊆ core 0 0 2 2 := by
        intro ω col
        refine ⟨(1,1),(1,1),by norm_num,by norm_num,Walk.refl ⟨col,?_⟩⟩
        norm_num [strictBox]
      rw [two, ← core_eq (by decide : 2 ≤ 2)] at low
      have b := (measureReal_mono incl).trans low
      rw [open_site_mass, Nolin.minority_formula] at b
      linarith
  rw [← Nat.sub_add_cancel (by omega : 2 ≤ sInf A), relaxed_square_padded] at low
  have m := Nolin.crossingLength_min (n := sInf A - 2) ⟨by omega,low⟩
  omega

theorem lower_length_product_of_guard {e b d : ℝ} (eh : e < 1/2) (bp : 0 < b)
    (guard : ∀ (p : Bias) (t : ℕ), |(p:ℝ)-(critical:ℝ)| * (t:ℝ)^(3/4:ℝ) ≤ b →
      Nolin.NoEarlier e p (t+1))
    (found : ∀ p : Bias, p ≠ critical → ∃ n, Nolin.below e p n)
    (dp : 0 < d) (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) :
    ∃ g η : ℝ, 0 < g ∧ 0 < η ∧ LowerLengthProduct e g η := by
  obtain ⟨k,kp,four⟩ := uniform_four_lower true dp sharp
  refine ⟨b*k,1/2-e,mul_pos bp kp,sub_pos.mpr eh,?_⟩
  intro p off near
  have witness := found p (fun h => off (congrArg Subtype.val h))
  have eq := nolinLength_eq_add_two eh near witness
  have bad : Nolin.below e p (Nolin.crossingLength e p) := by
    rw [Nolin.crossingLength, dite_eq_left witness]
    exact Nat.find_spec witness
  let n := nolinLength e p
  have big : 2 ≤ n := by dsimp [n]; omega
  have mass := four n big
  rw [free_four_exact] at mass
  have lower : b ≤ |(p:ℝ)-1/2| * (n:ℝ)^(3/4:ℝ) := by
    refine le_of_not_gt fun h => guard p n h.le _ ?_ bad
    dsimp [n]
    omega
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ex : (n:ℝ)^(3/4:ℝ) * (n:ℝ)^(5/4:ℝ) = (n:ℝ)^2 := by
    rw [← Real.rpow_add np]
    norm_num
  change k ≤ axialFour n * (n:ℝ)^(5/4:ℝ) at mass
  change b*k ≤ |(p:ℝ)-1/2| * (n:ℝ)^2 * axialFour n
  rw [← ex]
  exact (mul_le_mul lower mass kp.le (bp.le.trans lower)).trans_eq (by ring)

#print axioms nolinLength_eq_add_two
#print axioms lower_length_product_of_guard
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
