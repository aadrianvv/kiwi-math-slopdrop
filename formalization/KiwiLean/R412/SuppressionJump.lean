import KiwiLean.R412.SuppressionAnchor

/-!
# R412: the fine- and coarse-net estimates

Endpoints use their own signed variables. A comparison from a
suppressed point transfers the 80 s λ coarse transition from a nearby
anchor at cost at most 2 s λ. No comparison with small base distance
on a chosen lift enters this argument.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Threshold.Chain

variable {X I : Type*} {n : ℕ} {D ε s K lam : ℝ} (C : Chain X n D) {x y z : X}
  {A : Family I X}

structure Signs : Prop where
  left : ∀ y, C.raw.value 0 y = pdist C.metric C.raw.left y
  right : ∀ y, C.raw.value (Fin.last n) y = -pdist C.metric C.raw.right y
  jump : ∀ j x y, |C.raw.value j x - C.raw.value j y| ≤ 2*pdist C.metric x y

theorem end_jump (ha : C.Signs) (hs : 0 ≤ s) (he : 0 < ε) (hk : 0 < K) (hb : C.Payable A K)
    (hx : C.ended x) (hd : ε ≤ pdist C.metric x y) :
    ∃ j, 2*s*ε/25 ≤ |(C.net A hs he K).beta j y - (C.net A hs he K).beta j x| := by
  rcases hx with rfl|rfl
  · refine ⟨C.firstSite he,le_trans ?_ (le_abs_self _)⟩
    apply (A.budget C.raw.left (hb 0)).half_jump hs he hk <;>
      dsimp only [restricted,firstSite] <;> rw [ha.left]
    · rw [pdist_zero]
    · exact pdist_nn ..
    · rw [ha.left,pdist_zero]
      linarith
  · refine ⟨C.endSite ε,?_⟩
    rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    apply (A.budget C.raw.left (hb (Fin.last n))).half_jump hs he hk <;>
      dsimp only [restricted,endSite] <;> rw [ha.right]
    · exact neg_nonpos.mpr (pdist_nn ..)
    · rw [pdist_zero,neg_zero]
    · rw [ha.right,pdist_zero]
      linarith

theorem anchor_jump (ha : C.Signs) (hs : 0 ≤ s) (he : 0 < ε) (hk : 0 < K) (hb : C.Payable A K)
    (hg : C.ended x ∨ 1000*D ≤ |C.ρ x - C.ρ y|) (hd : ε ≤ pdist C.metric x y) :
    ∃ j, 2*s*ε/25 ≤ |(C.net A hs he K).beta j y - (C.net A hs he K).beta j x| :=
  hg.elim (fun h => C.end_jump ha hs he hk hb h hd) (fun h => C.gap_jump hs he hk hb h hd)

theorem beta_transfer (ha : C.Signs) (hs : 0 ≤ s) (he : 0 < ε) (K : ℝ) (A : Family I X)
    (j : C.selected ε) (x y : X) :
    |(C.net A hs he K).beta j x - (C.net A hs he K).beta j y| ≤
      s * (2*pdist C.metric x y) := by
  exact ((A.marking C.raw.left (C.raw.value j.val)).beta_jump_bound hs he K
    (C.raw.value j.val x) (C.raw.value j.val y)).trans
      (mul_le_mul_of_nonneg_left (ha.jump j.val x y) hs)

theorem suppression_jump (ha : C.Signs) (hs : 0 ≤ s) (hl : 0 < lam) (hk : 0 < K)
    (hb : C.Payable A K) (hz : C.suppressed lam z) (hd : 1001*lam ≤ pdist C.metric z y) :
    let N := C.net A hs (show 0 < 1000*lam by positivity) K
    ∃ j, 78*s*lam ≤ |N.beta j y - N.beta j z| := by
  obtain ⟨a,hnear,hgap⟩ := C.suppression_anchor hz y
  have he : 0 < 1000*lam := by positivity
  have hd' : 1000*lam ≤ pdist C.metric a y := by linarith [pdist_tri C.metric z a y]
  obtain ⟨j,hj⟩ := C.anchor_jump ha hs he hk hb hgap hd'
  have hu := (C.beta_transfer ha hs he K A j z a).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnear (by norm_num : (0:ℝ) ≤ 2)) hs)
  let N := C.net A hs he K
  have hh := abs_sub_le (N.beta j y) (N.beta j z) (N.beta j a)
  refine ⟨j,?_⟩
  change 78*s*lam ≤ |N.beta j y - N.beta j z|
  change 2*s*(1000*lam)/25 ≤ |N.beta j y - N.beta j a| at hj
  change |N.beta j z - N.beta j a| ≤ s*(2*lam) at hu
  linarith

end KiwiLean.R412.Threshold.Chain
