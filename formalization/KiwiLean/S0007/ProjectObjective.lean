import KiwiLean.S0007.CutBudget

/-! Sharp decomposition before bounding the tree cuts individually. It retains
the distinct tree-edge defects needed for the eventual shape/stability step. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {Q V : Type*} [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V]

theorem projected_weighted_bound (w l : V → ℝ) (hw : ∀ i,0≤w i) (hl : ∀ i,0≤l i)
    (f : V → Q) (D : Q → Q → ℝ) (R : V → V → ℝ) (ε n : ℝ)
    (hε : 0≤ε) (hn : 0≤n) (hd : ∀ i j,R i j-D (f i) (f j)≤ε)
    (hr : ∀ i j,R i j≤n) (hM : 0<weightMass (w+l)) :
    weightedK (w+l) R ≤ weightedNumerator (pushWeight f w) D/weightMass (w+l) +
      ε*weightMass (w+l)/2+n*weightMass l := by
  let W := weightMass w
  let L := weightMass l
  let M := weightMass (w+l)
  let A := weightedNumerator (pushWeight f w) D
  have Me : M=W+L := weightMass_add ..
  have wp : 0≤W := Finset.sum_nonneg fun i _ ↦ hw i
  have lp : 0≤L := Finset.sum_nonneg fun i _ ↦ hl i
  have old := weightSum_diff_bounded hw hd
  rw [← pushWeight_numerator f w D] at old
  change weightedNumerator w R - A ≤ ε*W^2/2 at old
  have h₁ := weightSum_bounded hw hl hr
  have h₂ := weightSum_bounded hl hw hr
  have h₃ := weightSum_bounded hl hl hr
  change weightSum w l R ≤ n*W*L at h₁
  change weightSum l w R ≤ n*L*W at h₂
  change weightSum l l R ≤ n*L*L at h₃
  have endErr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wp (by rw [Me]; linarith : W≤M) 2) hε
  have hnum : weightedNumerator (w+l) R≤A+ε*M^2/2+n*L*M := by
    unfold weightedNumerator at old ⊢
    simp only [weightSum_add_left,weightSum_add_right]
    rw [Me] at endErr ⊢
    nlinarith only [old,h₁,h₂,h₃,endErr,mul_nonneg hn (sq_nonneg L)]
  change weightedNumerator (w+l) R/M≤A/M+ε*M/2+n*L
  calc
    _ ≤ (A+ε*M^2/2+n*L*M)/M := div_le_div_of_nonneg_right hnum hM.le
    _ = _ := by have hm : M ≠ 0 := ne_of_gt hM; field_simp [hm]

/-- Keeping the sum over individual cross-masses is essential: a near
extremizer must have some almost maximally balanced tree edge. -/
theorem projected_cut_sum (T : SimpleGraph Q) [DecidableRel T.Adj] (hT : T.IsTree)
    (q : Q) (w l : V → ℝ) (hw : ∀ i,0≤w i) (hl : ∀ i,0≤l i) (f : V → Q)
    (R : V → V → ℝ) (ε n : ℝ) (hε : 0≤ε) (hn : 0≤n)
    (hd : ∀ i j,R i j-(T.dist (f i) (f j):ℝ)≤ε)
    (hr : ∀ i j,R i j≤n) (hM : 0<weightMass (w+l)) :
    weightedK (w+l) R ≤
      (∑ e∈T.edgeFinset,massOn (pushWeight f w) (rootSide T q e)*
        massOn (pushWeight f w) (rootSide T q e)ᶜ)/weightMass (w+l) +
      ε*weightMass (w+l)/2+n*weightMass l := by
  rw [← tree_weighted_distance T hT q]
  exact projected_weighted_bound w l hw hl f _ _ _ _ hε hn hd hr hM

#print axioms projected_cut_sum
end
end KiwiLean.S0007
