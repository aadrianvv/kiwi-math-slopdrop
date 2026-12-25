import KiwiLean.R404.RingRoughTripleGrid
import KiwiLean.R404.RingPitchToZero

/-! The patch length is fixed before requesting any error tolerance.
This allows the same finite cover to be used at every tolerance. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Finset Filter MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer

theorem rough_triple_patch (rings : RingGap) {b : ℝ} (bp : 0 < b) (bs : b ≤ 1/100) :
    ∃ w : ℝ, 0 < w ∧ ∀ ε : ℝ, 0 < ε → ∃ r M : ℝ, 0 < r ∧ ∀ {V : Set Site},
      Domain V → M ≤ radius V → ∀ D : Pointed V,
        (siteLaw critical).real (D.triplePatch π w r (3*b)) ≤ ε := by
  obtain ⟨K,kp,w,wp,wb,row⟩ := rough_row_budget rings pi_pos
    (show π < 2*π by linarith [pi_pos]) bp bs
  refine ⟨w,wp,?_⟩
  intro ε ep
  let η := ε/(4*(8*(K:ℝ)))
  have pos : 0 < η := by unfold η; positivity
  obtain ⟨d,M₁,dp,arms⟩ := small_tip_arms rings bp bs pos
  obtain ⟨k,small⟩ := ((pitch_tendsto_zero w).eventually_lt_const dp).exists
  obtain ⟨M₂,budget⟩ := row k
  have hp : 0 < rowPitch w k := div_pos wp (by positivity)
  have span : w ≤ ((2^k:ℕ):ℝ)*rowPitch w k := by
    unfold rowPitch
    push_cast
    field_simp
    exact le_rfl
  refine ⟨rowPitch w k/2, max M₁ M₂,half_pos hp,?_⟩
  intro V dom vm D
  have cheap (t : ℝ) : (siteLaw critical).real (arm V (D.tipDist t) (rowPitch w k) b) ≤ η := by
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
      (arms dom (max_le_iff.mp vm).1 D t).le
    rintro ω ⟨x,y,hx,hy,path⟩
    exact ⟨x,y,hx.trans small.le,hy,path⟩
  refine (D.triple_grid_bound dom.1 wb.le hp le_rfl (by positivity : 0 < (2:ℕ)^k) span
    (fun _ hj => mark_in_patch wp.le π hj)
    (budget dom (max_le_iff.mp vm).2 D _ (fun _ hy => hy)) cheap pos.le).trans_eq ?_
  unfold η
  field_simp

#print axioms rough_triple_patch
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
