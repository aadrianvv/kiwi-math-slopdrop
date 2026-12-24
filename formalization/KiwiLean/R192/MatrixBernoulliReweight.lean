module

public import KiwiLean.R192.MixedBernoulliStep
public import KiwiLean.R192.ResolventMonotonicity

@[expose] public section

/-! # The manuscript's actual single-mark inequality for a finite cloud -/

namespace KiwiLean.R192.MatrixBernoulliReweight

open Matrix MixedDiscriminantPositivity MixedDiscriminantNormalized MixedBernoulliStep
  BernoulliReplacement ResolventMonotonicity
open scoped MatrixOrder
noncomputable section
variable {n : ℕ}

/-- The toggled summand occupies the anchor slot. The other active slots
retain their own parameters, and unused slots are identities. -/
def testSlots (k : Fin n) (V : Slot n) (active : Finset (Fin n))
    (r : Fin n → ℝ) (X : Slot n) (j : Fin n) : Slot n :=
  if j = k then V else if j ∈ active then reweight (r j) X else 1

theorem one_mark_inequality {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (k : Fin n) (V : Slot n) (active : Finset (Fin n)) (r : Fin n → ℝ)
    (hr : ∀ j ∈ active, 0 < r j) (X : Slot n)
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hupper : X + V ≤ 1) :
    let H := fun b => mixed (testSlots k V active r (if b then X + V else X))
    p * mean p H ≤ mean p (fun b => indicator b * H b) := by
  have hstep : X ≤ X + V := by simpa using add_le_add_right hv X
  have hx' := hstep.trans hupper
  have hy := hx.trans hstep
  have psd (Y : Slot n) (hl : 0 ≤ Y) (hh : Y ≤ 1) (j : Fin n) :
      (testSlots k V active r Y j).PosSemidef := by
    by_cases hj : j = k
    · simpa [testSlots, hj] using hv.posSemidef
    by_cases hmem : j ∈ active
    · simpa [testSlots, hj, hmem] using
        (reweight_mem_interval (hr j hmem) hl hh).1.posSemidef
    · simpa [testSlots, hj, hmem] using (Matrix.PosDef.one : (1 : Slot n).PosDef).posSemidef
  have hmono (j : Fin n) :
      (testSlots k V active r (X + V) j - testSlots k V active r X j).PosSemidef := by
    by_cases hj : j = k
    · simp [testSlots, hj, Matrix.PosSemidef.zero]
    by_cases hmem : j ∈ active
    · simpa [testSlots, hj, hmem] using
        Matrix.le_iff.mp (reweight_mono (hr j hmem) hx hstep hupper)
    · simp [testSlots, hj, hmem, Matrix.PosSemidef.zero]
  dsimp only
  have hloc := mixed_mean_replacement_le hp0 hp1 (testSlots k V active r X)
    (testSlots k V active r (X + V)) (psd X hx hx') (psd (X + V) hy hupper) hmono
  convert hloc using 2 <;> congr 1 <;> funext b <;> cases b <;> rfl

end
end KiwiLean.R192.MatrixBernoulliReweight
