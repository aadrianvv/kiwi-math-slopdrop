import KiwiLean.R007.JointBallot
import KiwiLean.R007.LowSurvivalLower

/-! # Completing all cuts by a simultaneous ballot and slope test -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w : ℕ}

def added (m : ℕ) (v : ArrayPair w) (k : ℕ) : ℝ :=
  ∑ i, (min k (highStep m i) : ℕ) * ((v.2 i:ℝ) - v.1 i)

theorem raw_join (u : ArrayPair m) (v : ArrayPair w) (k : ℕ) :
    raw (extendPair u v) k = raw u k + added m v k := by
  have hx (x : Fin m → ℕ) (y : Fin w → ℕ) :
      cappedMass k (Fin.append x y) = cappedMass k x + ∑ i, min k (highStep m i)*y i := by
    unfold cappedMass highStep
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]
  simp only [raw,extendPair,hx,added,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,mul_sub,sum_sub_distrib]
  ring

theorem added_low (v : ArrayPair w) {k : ℕ} (hk : k ≤ m) :
    added m v k = k * (tiltSum v:ℝ) := by
  simp only [added,tiltSum,Int.cast_sum,Int.cast_sub,Int.cast_natCast,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [min_eq_left (show k ≤ highStep m i from by unfold highStep; omega)]

theorem added_high {v : ArrayPair w} {x : ℝ} (hv : v ∈ ballot (highStep m) x) (k : ℕ) :
    0 ≤ x + added m v k := by
  let f (i : Fin w) := min 1 ((k:ℝ)/highStep m i)
  have hp (i : Fin w) : 0 < (highStep m i:ℝ) := by unfold highStep; positivity
  have hm : Antitone f := by
    intro i j h
    apply min_le_min le_rfl
    apply div_le_div_of_nonneg_left (by positivity) (hp i)
    exact_mod_cast Nat.succ_le_succ (Nat.add_le_add_left h m)
  have he : added m v k = ∑ i, f i * (balStep (highStep m) v i:ℝ) := by
    apply sum_congr rfl
    intro i _
    simp only [balStep,Int.cast_mul,Int.cast_sub,Int.cast_natCast,f,←mul_assoc,
      min_mul_of_nonneg _ _ (hp i).le,one_mul,div_mul_cancel₀ _ (hp i).ne',Nat.cast_min,min_comm]
  rw [he]
  exact hv _ (by intro i; unfold f; positivity) hm (by intro i; exact min_le_left ..)

theorem join_cuts {x : ℝ} (hd : ((m+w:ℕ):ℝ) ≤ x) {u : ArrayPair m} {v : ArrayPair w}
    (hu : u ∈ fullCuts m (2*x)) (hv : v ∈ joint (highStep m) x) :
    gapTests id ⟨m+w,extendPair u v⟩ := by
  intro k hk
  change k ≤ m+w at hk
  have hs : (k:ℝ) ≤ raw (extendPair u v) k := by
    rw [raw_join]
    rcases le_total k m with h|h
    · rw [added_low _ h]
      exact le_add_of_le_of_nonneg (hu.1 k h) (mul_nonneg (by positivity) (by exact_mod_cast hv.2))
    have hc (z : Fin m → ℕ) : cappedMass k z = cappedMass m z := by
      apply sum_congr rfl
      intro i _
      rw [min_eq_right (i.isLt.trans_le h),min_eq_right i.isLt]
    have he : raw u k = raw u m := by rw [raw,hc,hc,raw]
    rw [he]
    linarith [hu.2,added_high hv.1 k,(show (k:ℝ) ≤ ((m+w:ℕ):ℝ) by exact_mod_cast hk)]
  rw [raw,le_sub_iff_add_le'] at hs
  change cappedMass k (extendPair u v).1 + k ≤ cappedMass k (extendPair u v).2
  exact_mod_cast hs

theorem sufficient_side (q : Tilt) (n : ℕ) {U : Set (ArrayPair m)} {x c : ℝ}
    (hd : ((m+w:ℕ):ℝ) ≤ x) (hu : U ⊆ fullCuts m (2*x))
    (h : ∀ u ∈ U, c ≤ (tailPairLaw q m w).real (finishes n u w ∩ joint (highStep m) x)) :
    (pairLaw q m).real U * c ≤
      (pairLaw q (m+w)).real {v | gapTests id ⟨m+w,v⟩ ∧ sizeOfArrays (m+w) v = n} := by
  let F (u : ArrayPair m) := {v : ArrayPair w | gapTests id ⟨m+w,extendPair u v⟩ ∧
    sizeOfArrays (m+w) (extendPair u v) = n}
  have hh (u : ArrayPair m) : U.indicator (fun _ => c) u ≤ (tailPairLaw q m w).real (F u) := by
    by_cases h' : u ∈ U
    · rw [Set.indicator_of_mem h']
      exact (h u h').trans (measureReal_mono (fun _ hv => ⟨join_cuts hd (hu h') hv.2,hv.1⟩))
    rw [Set.indicator_of_notMem h']
    exact measureReal_nonneg
  have hi := (integrable_const (μ:=pairLaw q m) c).indicator (Set.to_countable U).measurableSet
  have hl := integral_mono hi (sections_integrable _ _ F) hh
  rw [integral_indicator_const _ (Set.to_countable U).measurableSet,smul_eq_mul] at hl
  conv_rhs =>
    rw [measureReal_def,←(append_wing_pair_law q m w).measure_preimage
      (Set.to_countable _).measurableSet.nullMeasurableSet,←measureReal_def,real_sections]
  exact hl

#print axioms sufficient_side
end KiwiLean.R007.Switch.Low
