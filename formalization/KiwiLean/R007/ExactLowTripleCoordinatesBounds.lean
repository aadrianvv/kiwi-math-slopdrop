import KiwiLean.R007.ExactBoxedTrueTolerance
/-! Genuine low tolerance and charge coordinates; the upper
tolerance uses its ACTUAL last cut and is not an extra assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
private theorem numeric_triple (z a b R:ℝ)(rn:0≤R)(zp:0≤z)(zu:z≤2*R/(1/8))
    (X:-R≤a ∧ a≤R)(Y:-R≤b ∧ b≤R):
    (- (16*R)≤z ∧ z≤16*R) ∧ (- (16*R)≤a ∧ a≤16*R) ∧ (- (16*R)≤b ∧ b≤16*R):=by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only[rn,zp,zu,X.1,X.2,Y.1,Y.2]
theorem realized_triple_bounds {M R:ℝ}{L:ℕ}(mp:0<M)(rn:0≤R)(lp:0<L)(mass0:M/8≤(L:ℝ))
    (x:ArrayPair L)(pos:0≤cutTolerance lp (contrastRow x))
    (wing1:|centeredWingMark M mp x.1|≤R)(wing2:|centeredWingMark M mp x.2|≤R):
    normalizedLowTriple M mp lp x∈Set.Icc (-(16*R)) (16*R) ×ˢ (Set.Icc (-(16*R)) (16*R) ×ˢ Set.Icc (-(16*R)) (16*R)):=by
  have H:=boxed_true_tolerance (a:=1/8) mp (by norm_num) lp (by linarith) x pos wing1 wing2
  have W1:=abs_le.mp (show |centeredWingMark M mp x.1|≤R from wing1)
  have W2:=abs_le.mp (show |centeredWingMark M mp x.2|≤R from wing2)
  change (- (16*R)≤(normalizedLowTriple M mp lp x).1 ∧ (normalizedLowTriple M mp lp x).1≤16*R) ∧
      (- (16*R)≤centeredWingMark M mp x.1 ∧ centeredWingMark M mp x.1≤16*R) ∧
      (- (16*R)≤centeredWingMark M mp x.2 ∧ centeredWingMark M mp x.2≤16*R)
  exact numeric_triple _ _ _ R rn H.1 H.2 W1 W2
#print axioms realized_triple_bounds
end KiwiLean.R007.BlockFourier.MacroBridge

