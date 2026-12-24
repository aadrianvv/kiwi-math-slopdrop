import KiwiLean.P5e.ChildSplit

/-! A passing outer test supplies a genuinely good whole path
on which each of the two sibling pieces is unchanged up to translation. -/
namespace KiwiLean.P5e.Pieces
open MeasureTheory ProbabilityTheory KiwiLean.P5d
noncomputable section

variable {N d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

def Preserves (b : Fin N) (f g : WalkPath d) : Prop :=
  ∃ x y : VectorD d, ∀ t : ↥unitInterval,
    ((N:ℝ)*(t:ℝ) ≤ b.val → g t = f t + x) ∧
    ((b.val:ℝ)+1 ≤ N*(t:ℝ) → g t = f t + y)

theorem replacement (hn : 0 < N) (b : Fin N) (f z : WalkPath d) (hf : f 0 = 0) :
    Preserves b f (siblings hn b f + insertPiece b z) := by
  let w := segment hn b f
  refine ⟨0,insertPiece b z 1 - insertPiece b w 1,fun t ↦ ?_⟩
  have he : siblings hn b f t + insertPiece b w t = f t :=
    congrArg (fun u : WalkPath d ↦ u t) (siblings_add hn b f hf)
  change (_ → siblings hn b f t + insertPiece b z t = f t + 0) ∧
    (_ → siblings hn b f t + insertPiece b z t = f t + (insertPiece b z 1 - insertPiece b w 1))
  constructor
  · intro ht
    rw [← he]
    have hz (u : WalkPath d) : insertPiece b u t = 0 := by
      change (Real.sqrt N)⁻¹ • (u (clock b t)-u 0) = 0
      rw [clock_left b ht,sub_self,smul_zero]
    rw [hz,hz,add_zero,add_zero]
  · intro ht
    have hc : clock b (1:↥unitInterval) = 1 := by
      apply clock_right
      change (b.val:ℝ)+1 ≤ (N:ℝ)*1
      rw [mul_one]
      exact_mod_cast Nat.succ_le_of_lt b.isLt
    have hz (u : WalkPath d) : insertPiece b u t = insertPiece b u 1 := by
      change (Real.sqrt N)⁻¹ • (u (clock b t)-u 0) = (Real.sqrt N)⁻¹ • (u (clock b 1)-u 0)
      rw [clock_right b ht,hc]
    rw [← he,hz z,hz w]
    abel

theorem good_surrogate (H : BrownianMesh X μ B) (hn : 0 < N) (b : Fin N)
    (S : Set (WalkPath d)) (f : WalkPath d) (hf : f 0 = 0)
    (h : f ∉ (childSplit H hn b).outside S) :
    ∃ g ∉ S, Preserves b f g := by
  by_contra hbad
  apply h
  intro z _
  by_contra hg
  exact hbad ⟨_,hg,replacement hn b f z hf⟩

#print axioms good_surrogate
end
end KiwiLean.P5e.Pieces