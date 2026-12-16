import KiwiLean.R412.RawGap

/-!
# R412 §6 (9)–(10): endpoint comparison and clipping

Projection along the long edge retains the whole common-edge gain.
Both endpoint comparisons are needed: a lower bound before clipping
alone would not rule out a tie in a saturated region.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412

theorem clip_gap {x y D k : ℝ} (hd : k ≤ D) (hx : k ≤ D-x)
    (hy : k ≤ y) (hxy : k ≤ y-x) : k ≤ clip D y - clip D x := by
  apply le_sub_iff_add_le.mpr
  apply le_max_of_le_right
  unfold clip
  rcases max_choice (0:ℝ) (min D x) with hh|hh
  · rw [hh,add_zero]
    exact le_min hd hy
  rw [hh]
  exact le_min (by linarith [min_le_right D x]) (by linarith [min_le_right D x])

namespace SplitTree

variable {V E J : Type*} (T : SplitTree V E) [Fintype E] [Fintype J]
  {o : V} {leaf : J → V} {e : E} {x y u v : E → ℝ} {p q : V → ℝ} {A L k a b t : ℝ}

/-- No competing scores on either side. This applies in particular
to nominal endpoints and to points crossing a seam in the open edge. -/
theorem raw_exact (hl : T.spans leaf) (hu : T.suppressed e false x)
    (hv : T.suppressed e true x) : T.raw leaf x e (x e) := by
  obtain ⟨_,X,Y,hX,hY,_⟩ := T.raw_exists hl x e
  exact ⟨X,Y,hX,hY,by rw [T.side_zero hu hX,T.side_zero hv hY]; ring⟩

/-- Equation (10), from the nominal near endpoint. -/
theorem project_rise (ho : ∀ f, T.side f o = false) (hl : T.spans leaf)
    (hk : (Fintype.card E:ℝ) ≤ k) (hL : 0 ≤ L) (hA : 2*(2*k+1)*L ≤ A)
    (hd : (A/2)*b ≤ T.cost e) (hu : T.raw leaf u e 0)
    (hy : T.point o leaf y q) (h : T.compares e u y A L b) :
    (A/2)*b ≤ T.project e q := by
  obtain ⟨w,hw⟩ := T.raw_exists hl y e
  rw [T.project_raw ho hy hw]
  exact le_max_of_le_right (le_min hd (by linarith [T.raw_rise hl hk hL hA h hu hw]))

/-- An artificial prolongation cannot be used when the nominal remaining
length is positive. The upper bound is measured relative to the nominal
endpoint, not relative to the longer tree edge. -/
theorem project_room (ho : ∀ f, T.side f o = false) (hl : T.spans leaf)
    (hk : (Fintype.card E:ℝ) ≤ k) (hL : 0 ≤ L) (hA : 2*(2*k+1)*L ≤ A)
    (ha : 0 ≤ a) (ht : a ≤ t) (hv : T.raw leaf v e (A*t))
    (hx : T.point o leaf x p) (h : T.compares e x v A L (t-a)) :
    T.project e p ≤ A*t-(A/2)*(t-a) := by
  obtain ⟨w,hw⟩ := T.raw_exists hl x e
  have hk' : 0 ≤ k := le_trans (Nat.cast_nonneg _) hk
  have hA' : 0 ≤ A := le_trans (by positivity) hA
  rw [T.project_raw ho hx hw]
  exact max_le (by linarith [mul_nonneg hA' ha,mul_nonneg hA' (ha.trans ht)])
    (min_le_of_right_le (by linarith [T.raw_rise hl hk hL hA h hw hv]))

/-- The gap after clipping. The actual tree edge may be longer than its
nominal length A*t. -/
theorem project_gap (ho : ∀ f, T.side f o = false) (hl : T.spans leaf)
    (hk : (Fintype.card E:ℝ) ≤ k) (hL : 0 ≤ L) (hA : 2*(2*k+1)*L ≤ A)
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ t) (hd : A*t ≤ T.cost e)
    (hu : T.raw leaf u e 0) (hv : T.raw leaf v e (A*t))
    (hx : T.point o leaf x p) (hy : T.point o leaf y q)
    (huy : T.compares e u y A L b) (hxv : T.compares e x v A L (t-a))
    (hxy : T.compares e x y A L (b-a)) :
    (A/2)*(b-a) ≤ T.project e q - T.project e p := by
  obtain ⟨w,hw⟩ := T.raw_exists hl x e
  obtain ⟨w',hw'⟩ := T.raw_exists hl y e
  have hk' : 0 ≤ k := le_trans (Nat.cast_nonneg _) hk
  have hA' : 0 ≤ A := le_trans (by positivity) hA
  have h₁ := mul_nonneg hA' ha
  have h₂ := mul_le_mul_of_nonneg_left ht hA'
  have h₃ := mul_nonneg hA' (ha.trans hab)
  rw [T.project_raw ho hx hw,T.project_raw ho hy hw']
  exact clip_gap (by linarith) (by linarith [T.raw_rise hl hk hL hA hxv hw hv])
    (by linarith [T.raw_rise hl hk hL hA huy hu hw']) (T.raw_rise hl hk hL hA hxy hw hw')

end SplitTree
end KiwiLean.R412
