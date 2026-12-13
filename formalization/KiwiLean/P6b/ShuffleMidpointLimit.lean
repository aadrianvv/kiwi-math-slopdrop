import KiwiLean.P6b.ShuffleCondition

/-! Midpoint failure goes to zero for two linear-size chains and sufficiently
small linear comparison degree. No independence of adjacent slots assumed. -/
namespace KiwiLean.P6b.TwoPart
open Finset Filter
open scoped Topology
noncomputable section

open Classical in
def midpointBad (n j k D : ℕ) : ℝ :=
  ((((range n).powersetCard j).filter (fun S ↦
    ((range k) ∩ S).card ≤ D ∨ (S \ range k).card ≤ D ∨ (range k \ S).card ≤ D ∨
      (range n \ (range k ∪ S)).card ≤ D)).card:ℝ) / (n.choose j:ℝ)

open Classical in
theorem midpoint_bad_limit {N J K D : ℕ → ℕ} {a d : ℝ}
    (hN : Tendsto N atTop atTop)
    (hJ : Tendsto (fun n ↦ (J n:ℝ)/N n) atTop (𝓝 a))
    (hK : Tendsto (fun n ↦ (K n:ℝ)/N n) atTop (𝓝 (1/2)))
    (hD : Tendsto (fun n ↦ (D n:ℝ)/N n) atTop (𝓝 d))
    (hJf : ∀ᶠ n in atTop, 2 ≤ J n ∧ J n ≤ N n)
    (hKf : ∀ᶠ n in atTop, K n ≤ N n)
    (hd₁ : d < a/2) (hd₂ : d < (1-a)/2) :
    Tendsto (fun n ↦ midpointBad (N n) (J n) (K n) (D n)) atTop (𝓝 0) := by
  let c := (min (a/2) ((1-a)/2)-d)/2
  have hc : 0 < c := by unfold c; exact half_pos (sub_pos.mpr (lt_min hd₁ hd₂))
  have hc1 : d+c < a/2 := by
    have H := min_le_left (a/2) ((1-a)/2)
    dsimp [c]
    linarith
  have hc2 : d+c < (1-a)/2 := by
    have H := min_le_right (a/2) ((1-a)/2)
    dsimp [c]
    linarith
  let x (n : ℕ) := (J n:ℝ)/N n
  let y (n : ℕ) := (K n:ℝ)/N n
  let z (n : ℕ) := (D n:ℝ)/N n
  have hz : Tendsto (fun n ↦ z n+c) atTop (𝓝 (d+c)) := hD.add_const c
  have hxy : Tendsto (fun n ↦ y n*x n) atTop (𝓝 (a/2)) := by
    convert hK.mul hJ using 1
    ring
  have hyx : Tendsto (fun n ↦ x n-y n*x n) atTop (𝓝 (a/2)) := by
    convert hJ.sub hxy using 1
    ring
  have hy : Tendsto (fun n ↦ y n-y n*x n) atTop (𝓝 ((1-a)/2)) := by
    convert hK.sub hxy using 1
    ring
  have hlast : Tendsto (fun n ↦ 1-y n-x n+y n*x n) atTop (𝓝 ((1-a)/2)) := by
    convert (((tendsto_const_nhds (x := (1:ℝ))).sub hK).sub hJ).add hxy using 1
    ring
  have hn : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have herr := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hn).const_mul (1/(4*c^2))
  rw [mul_zero] at herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr ?_ ?_
  · exact .of_forall fun _ ↦ by unfold midpointBad; positivity
  filter_upwards [hJf,hKf,hN.eventually (eventually_gt_atTop 0),
    hz.eventually_lt hxy hc1,hz.eventually_lt hyx hc1,hz.eventually_lt hy hc2,
    hz.eventually_lt hlast hc2] with n hj hk hNpos h₁ h₂ h₃ h₄
  have hm : 0 < (N n:ℝ) := Nat.cast_pos.mpr hNpos
  have hδ : 0 < c*(N n:ℝ) := mul_pos hc hm
  let μ := (K n:ℝ)*(J n:ℝ)/N n
  have hmul₁ : (y n*x n)*(N n:ℝ) = μ := by
    unfold μ y x
    field_simp
  have hmul₂ : (x n-y n*x n)*(N n:ℝ) = J n-μ := by
    rw [sub_mul,hmul₁]
    unfold x
    field_simp
  have hmul₃ : (y n-y n*x n)*(N n:ℝ) = K n-μ := by
    rw [sub_mul,hmul₁]
    unfold y
    field_simp
  have hmul₄ : (1-y n-x n+y n*x n)*(N n:ℝ) = N n-K n-J n+μ := by
    rw [add_mul,sub_mul,sub_mul,one_mul,hmul₁]
    unfold x y
    field_simp
  have hmulz : (z n+c)*(N n:ℝ) = D n+c*N n := by
    unfold z
    field_simp
  have hdom := shuffle_four_counts
    (A := range (N n)) (C := range (K n)) (fun x hx ↦ mem_range.mpr ((mem_range.mp hx).trans_le hk))
    (j := J n) hj.1 (by simpa using hj.2) (D n) hδ (by
      simp only [card_range]
      exact ⟨by simpa only [hmulz,hmul₁] using (mul_lt_mul_of_pos_right h₁ hm),
        by simpa only [hmulz,hmul₂] using (mul_lt_mul_of_pos_right h₂ hm),
        by simpa only [hmulz,hmul₃] using (mul_lt_mul_of_pos_right h₃ hm),
        by simpa only [hmulz,hmul₄] using (mul_lt_mul_of_pos_right h₄ hm)⟩)
  simp only [card_range] at hdom
  calc
    _ ≤ (K n:ℝ)/(4*(c*(N n:ℝ))^2) := by simpa only [midpointBad] using hdom
    _ ≤ (N n:ℝ)/(4*(c*(N n:ℝ))^2) := by gcongr
    _ = _ := by field_simp

#print axioms midpoint_bad_limit
end
end KiwiLean.P6b.TwoPart
