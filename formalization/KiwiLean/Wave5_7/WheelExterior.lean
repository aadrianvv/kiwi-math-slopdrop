import KiwiLean.Wave5_7.WheelPlanar

namespace KiwiLean.Wave5_7
open SimpleGraph

def ClosedSegment (p q r : Plane) : Prop := ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ lerp t p q = r

def rimTrace {d : ℕ} (P : Plane) : Prop :=
  ∃ i j : Fin (8*d), rimAdj (8*d) i.val j.val ∧ ClosedSegment (rimPoint i) (rimPoint j) P

theorem rimTrace_border {d : ℕ} (hd : 0 < d) {P : Plane} (h : rimTrace (d:=d) P) :
    triangleBorder (wheelSpan d) P := by
  obtain ⟨i,j,hij,t,h₀,h₁,rfl⟩ := h
  by_cases h0 : t = 0
  · subst t
    simpa [lerp] using rimPoint_border i
  by_cases h1 : t = 1
  · subst t
    simpa [lerp] using rimPoint_border j
  obtain ⟨_,h⟩ | ⟨_,h⟩ | ⟨k,_,h⟩ := rimSegmentInterior hd hij ⟨t,lt_of_le_of_ne h₀ (Ne.symm h0),
    lt_of_le_of_ne h₁ h1,rfl⟩
  · exact ⟨⟨h.1.le,h.2.1.ge,h.2.2.le⟩,fun h' => ne_of_gt h'.2.1 h.2.1⟩
  · exact ⟨⟨h.1.le,h.2.1.le,h.2.2.ge⟩,fun h' => ne_of_gt h'.2.2 h.2.2⟩
  · exact ⟨⟨h.1.ge,h.2.1.le,h.2.2.1.le⟩,fun h' => ne_of_gt h'.1 h.1⟩

theorem unit_interval_cover {x : ℝ} (h₀ : 0 ≤ x) {n : ℕ} (hn : 0 < n) (h₁ : x ≤ n) :
    ∃ i : ℕ, i < n ∧ (i:ℝ) ≤ x ∧ x ≤ (i:ℝ)+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : x ≤ (n:ℝ)
    · by_cases he : n = 0
      · subst n
        exact ⟨0,by omega,by simpa using h₀,by norm_num at h₁ ⊢; exact h₁⟩
      · obtain ⟨i,hi,ha,hb⟩ := ih (Nat.pos_of_ne_zero he) h
        exact ⟨i,by omega,ha,hb⟩
    · exact ⟨n,by omega,(le_of_not_ge h),by exact_mod_cast h₁⟩

theorem triangle_border_rimTrace {d : ℕ} (hd : 0 < d) {P : Plane}
    (h : triangleBorder (wheelSpan d) P) : rimTrace (d:=d) P := by
  have hm := wheelSpan_pos hd
  obtain ⟨⟨hx,hL,hU⟩,hn⟩ := h
  have hx₀ : -1 ≤ P.1 := by
    have H : 0 ≤ wheelSpan d * (P.1+1) := by
      unfold triangleLower at hL
      unfold triangleUpper at hU
      linarith
    have H' := nonneg_of_mul_nonneg_right H hm
    linarith
  have hx₁ : P.1 ≤ 1 := by unfold triangleRight at hx; linarith
  by_cases hLo : triangleLower (wheelSpan d) P = 0
  · refine ⟨rimZero hd,rimLeft hd,Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)),?_⟩
    · change 8*d-1+1 = 8*d; omega
    · rw [rimPoint_zero,rimPoint_left]
      refine ⟨(1-P.1)/2,by linarith,by linarith,Prod.ext ?_ ?_⟩
      · simp only [lerp]; ring
      · simp only [lerp]
        unfold triangleLower at hLo
        linarith
  by_cases hUp : triangleUpper (wheelSpan d) P = 0
  · refine ⟨rimTop hd,rimLeft hd,Or.inl ?_,?_⟩
    · change 8*d-2+1 = 8*d-1; omega
    · rw [rimPoint_top,rimPoint_left]
      refine ⟨(1-P.1)/2,by linarith,by linarith,Prod.ext ?_ ?_⟩
      · simp only [lerp]; ring
      · simp only [lerp]
        unfold triangleUpper at hUp
        linarith
  have hR : P.1 = 1 := by
    have hr : ¬ 0 < triangleRight P :=
      fun hp => hn ⟨hp,lt_of_le_of_ne hL (Ne.symm hLo),lt_of_le_of_ne hU (Ne.symm hUp)⟩
    unfold triangleRight at hr
    linarith
  let m := 8*d-2
  have hc : (m:ℝ) = wheelSpan d := Nat.cast_sub (show 2 ≤ 8*d by omega)
  let x := (P.2 + wheelSpan d)/2
  have ha : 0 ≤ x := by
    unfold x triangleLower at *
    rw [hR] at hL
    linarith
  have hb : x ≤ (m : ℝ) := by
    unfold x triangleUpper at *
    rw [hR] at hU
    linarith
  obtain ⟨i,hi,hl,hr⟩ := unit_interval_cover ha (show 0 < m by dsimp [m]; omega) hb
  have hi' : i+2 < 8*d := by dsimp [m] at hi; omega
  let I : Fin (8*d) := ⟨i,by omega⟩
  let J : Fin (8*d) := ⟨i+1,by omega⟩
  refine ⟨I,J,Or.inl rfl,?_⟩
  have hI : I.val+1 ≠ 8*d := by dsimp [I]; omega
  have hJ : J.val+1 ≠ 8*d := by dsimp [J]; omega
  simp only [rimPoint,hI,hJ,ite_false]
  refine ⟨x-i,by linarith,by linarith,Prod.ext ?_ ?_⟩
  · simp only [lerp]
    linarith
  · simp only [lerp,wheelY,I,J,Nat.cast_add,Nat.cast_one,x]
    ring

/-- All vertices are in the convex triangle, exactly the rim vertices
are on its boundary, and the rim edges trace the entire boundary. -/
theorem wheel_outer_rim {d : ℕ} (hd : 0 < d) :
    (∀ v : WheelV d, triangleClosed (wheelSpan d) (wheelPoint v)) ∧
    (∀ v : WheelV d, triangleBorder (wheelSpan d) (wheelPoint v) ↔ ∃ i, v = rimVertex hd i) ∧
    ∀ P : Plane, triangleBorder (wheelSpan d) P ↔ rimTrace (d:=d) P := by
  refine ⟨?_,?_,fun _ => ⟨triangle_border_rimTrace hd,rimTrace_border hd⟩⟩
  · intro v
    rcases wheel_point_interior_or_rim hd v with h | ⟨i,_,he⟩
    · exact ⟨h.1.le,h.2.1.le,h.2.2.le⟩
    · rw [he]
      exact (rimPoint_border i).1
  · intro v
    constructor
    · intro h
      rcases wheel_point_interior_or_rim hd v with h' | ⟨i,he,_⟩
      · exact (h.2 h').elim
      · exact ⟨i,he⟩
    · rintro ⟨i,rfl⟩
      rw [wheelPoint_rim]
      exact rimPoint_border i

theorem rimAdj_symm {n i j : ℕ} (h : rimAdj n i j) : rimAdj n j i := by
  unfold rimAdj at *
  tauto

theorem rim_vertices_adj {d : ℕ} (hd : 0 < d) (i j : Fin (8*d)) :
    (wheel d).Adj (rimVertex hd i) (rimVertex hd j) ↔ rimAdj (8*d) i.val j.val := by
  let q : Fin d := ⟨d-1,by omega⟩
  have side (i j : Fin (8*d)) (h : WheelStep d (spoke i q) (spoke j q)) :
      rimAdj (8*d) i.val j.val := by
    change WheelStep d (Sum.inr (i,q)) (Sum.inr (j,q)) at h
    cases h with
    | radial i p r h => omega
    | rim i j q hq h => exact h
  constructor
  · intro h
    change WheelStep d (spoke i q) (spoke j q) ∨ WheelStep d (spoke j q) (spoke i q) at h
    exact h.elim (side i j) (fun h => rimAdj_symm (side j i h))
  · intro h
    exact Or.inl (WheelStep.rim i j q (show d-1+1=d by omega) h)

theorem triangleClosed_lerp {m t : ℝ} {a b : Plane} (ha : triangleClosed m a)
    (hb : triangleClosed m b) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    triangleClosed m (lerp t a b) := by
  have H (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ (1-t)*u+t*v :=
    add_nonneg (mul_nonneg (by linarith) hu) (mul_nonneg h₀ hv)
  have hR := H _ _ ha.1 hb.1
  have hL := H _ _ ha.2.1 hb.2.1
  have hU := H _ _ ha.2.2 hb.2.2
  simp only [triangleRight,triangleLower,triangleUpper] at hR hL hU
  simp only [triangleClosed,triangleRight,triangleLower,triangleUpper,lerp]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- All edge segments are contained in the closed triangle. Its entire
boundary is the cycle induced by the terminal vertices. -/
theorem wheel_drawing_edges_in_triangle {d : ℕ} (hd : 0 < d) :
    ∀ (a b : WheelV d) (P : Plane), ClosedSegment (wheelPoint a) (wheelPoint b) P →
      triangleClosed (wheelSpan d) P := by
  rintro a b P ⟨t,h₀,h₁,rfl⟩
  exact triangleClosed_lerp ((wheel_outer_rim hd).1 a) ((wheel_outer_rim hd).1 b) h₀ h₁

#print axioms wheel_outer_rim
end KiwiLean.Wave5_7
