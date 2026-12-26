import KiwiLean.R033.PhysicalInteriorTest
import KiwiLean.R033.PhysicalShellLaw

/-! Exact change of variable for all four charts on the intermediate
annulus. This only uses a positive factor common to every coefficient. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM

theorem interior_clock {x J R : ℝ} (rp : 0 < R)
    (lo : exp (-1/(2*exp J)) ≤ |x|) (hi : |x| ≤ exp (-(exp J/R))) :
    ∃ t ∈ Icc (log 2+J) (log R-J), ∃ sg : Bool, x = (if sg then -1 else 1)*exp (-exp (-t)) := by
  let v := -log |x|
  have xp : 0 < |x| := (exp_pos _).trans_le lo
  have sm : exp J / R ≤ v := by
    have := (Real.log_le_iff_le_exp xp).mpr hi
    unfold v
    linarith only [this]
  have vp : 0 < v := (by positivity : 0 < exp J/R).trans_le sm
  have big : v ≤ 1/(2*exp J) := by
    have := (Real.le_log_iff_exp_le xp).mpr lo
    unfold v
    rw [neg_div] at this
    linarith only [this]
  have le : log 2 + J ≤ -log v := by
    have h := Real.log_le_log vp big
    rw [log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num)
      (by positivity),log_exp] at h
    linarith only [h]
  have ge : -log v ≤ log R - J := by
    have h := Real.log_le_log (by positivity) sm
    rw [log_div (by positivity) rp.ne',log_exp] at h
    linarith only [h]
  refine ⟨-log v,⟨le,ge⟩,?_⟩
  rw [neg_neg,exp_log vp]
  unfold v
  rw [neg_neg,exp_log xp]
  rcases le_total 0 x with h|h
  · exact ⟨false,by simp [abs_of_nonneg h]⟩
  exact ⟨true,by simp [abs_of_nonpos h]⟩

theorem physicalWall_piece {F : FBM (1/2)} {n : ℕ} {S : Set ℝ} {f : ℝ → ℝ}
    {z : Fin 3 → DyadicWorld F} (hz : z ∈ physicalWall F (terminalCut n) S f)
    {t : ℝ} (ht : t ∈ S) (rev sg : Bool) :
    (∑ i ∈ Finset.range (prefixCover (terminalCut n)),
      refPiece F (refOrdering F z rev) i (terminalScale n) sg t) ≤ f t := by
  cases rev <;> cases sg
  · exact hz 0 t ht
  · exact hz 1 t ht
  · exact hz 2 t ht
  · exact hz 3 t ht

theorem physicalInteriorTest_of_read {F : FBM (1/2)} {n : ℕ} {z : Fin 3 → DyadicWorld F}
    {J : ℝ} (read : ∀ t ∈ Icc (log 2+J) (log (terminalScale n)-J), ∀ rev sg : Bool,
      shiftedKacRead (n+1) (orderedDegree F n rev z) (if sg then -1 else 1) t < 0) :
    z ∈ physicalInteriorTest F n J := by
  intro rev x lo hi
  obtain ⟨t,ht,sg,rfl⟩ := interior_clock (by unfold terminalScale; positivity) lo hi
  have h := read t ht rev sg
  rw [shiftedKacRead_actual] at h
  exact neg_of_mul_neg_right h (by unfold pulse; positivity)

#print axioms physicalWall_piece
#print axioms physicalInteriorTest_of_read
end KiwiLean.R033
