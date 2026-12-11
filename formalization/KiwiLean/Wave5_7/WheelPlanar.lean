import KiwiLean.Wave5_7.WheelRimDraw

namespace KiwiLean.Wave5_7
open SimpleGraph

def bottomEdge {d : ℕ} (hd : 0 < d) : Sym2 (WheelV d) :=
  s(rimVertex hd (rimZero hd),rimVertex hd (rimLeft hd))

def topEdge {d : ℕ} (hd : 0 < d) : Sym2 (WheelV d) :=
  s(rimVertex hd (rimTop hd),rimVertex hd (rimLeft hd))

def edgeLocus {d : ℕ} (hd : 0 < d) (P : Plane) (e : Sym2 (WheelV d)) : Prop :=
  (∃ i q, e = spokeEdge i q ∧ radialInterior i q P) ∨
  (e = bottomEdge hd ∧ rimBottomInterior (wheelSpan d) P) ∨
  (e = topEdge hd ∧ rimTopInterior (wheelSpan d) P) ∨
  ∃ k, e = rimSideEdge hd k ∧ rimSideInterior k P

theorem edge_in_locus {d : ℕ} (hd : 0 < d) {a b : WheelV d} {P : Plane}
    (h : (wheel d).Adj a b) (hP : OpenSegment (wheelPoint a) (wheelPoint b) P) :
    edgeLocus hd P s(a,b) := by
  have H {a b : WheelV d} (h : WheelStep d a b)
      (hP : OpenSegment (wheelPoint a) (wheelPoint b) P) : edgeLocus hd P s(a,b) := by
    cases h with
    | start i q h =>
      have he : s(hub d,spoke i q) = spokeEdge i q := by rw [spokeEdge,Sym2.eq_swap]; simp [h]
      exact Or.inl ⟨i,q,he,radialSegmentInterior hd he hP⟩
    | radial i q r h =>
      have hR : r.val ≠ 0 := by omega
      have he : finPred r = q := Fin.ext (by change r.val-1 = q.val; omega)
      have hEq : s(spoke i q,spoke i r) = spokeEdge i r := by
        rw [spokeEdge,Sym2.eq_swap]
        simp only [hR,ite_false]
        change s(spoke i r,spoke i q) = s(spoke i r,spoke i (finPred r))
        rw [he]
      exact Or.inl ⟨i,r,hEq,radialSegmentInterior hd hEq hP⟩
    | rim i j q hq h =>
      have he : q = (⟨d-1,by omega⟩ : Fin d) := Fin.ext (by change q.val = d-1; omega)
      rw [he] at hP ⊢
      change OpenSegment (wheelPoint (rimVertex hd i)) (wheelPoint (rimVertex hd j)) P at hP
      rw [wheelPoint_rim, wheelPoint_rim] at hP
      exact Or.inr (rimSegmentInterior hd h hP)
  rcases h with h | h
  · exact H h hP
  · rw [Sym2.eq_swap]
    exact H h (openSegment_swap.mp hP)

theorem sideInterior_unique {d : ℕ} {i j : Fin (8*d)} {P : Plane}
    (h : rimSideInterior i P) (h' : rimSideInterior j P) : i = j := by
  obtain ⟨_,_,_,h₁,h₂⟩ := h
  obtain ⟨_,_,_,h₃,h₄⟩ := h'
  unfold wheelY at h₁ h₂ h₃ h₄
  have H : (i.val:ℝ) < (j.val:ℝ)+1 := by linarith
  have J : (j.val:ℝ) < (i.val:ℝ)+1 := by linarith
  exact Fin.ext (le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast H))
    (Nat.le_of_lt_succ (by exact_mod_cast J)))

theorem edgeLocus_unique {d : ℕ} (hd : 0 < d) {P : Plane} {e f : Sym2 (WheelV d)}
    (h : edgeLocus hd P e) (h' : edgeLocus hd P f) : e = f := by
  rcases h with ⟨i,q,rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨i,rfl,h⟩ <;>
    rcases h' with ⟨j,r,rfl,h'⟩ | ⟨rfl,h'⟩ | ⟨rfl,h'⟩ | ⟨j,rfl,h'⟩
  all_goals try rfl
  · obtain ⟨rfl,rfl⟩ := radialInterior_disjoint hd h h'
    rfl
  · exact (ne_of_gt (radialInterior_interior hd h).2.1 h'.2.1).elim
  · exact (ne_of_gt (radialInterior_interior hd h).2.2 h'.2.2).elim
  · exact (ne_of_gt (radialInterior_interior hd h).1 h'.1).elim
  · exact (ne_of_gt (radialInterior_interior hd h').2.1 h.2.1).elim
  · exact (ne_of_gt h'.2.1 h.2.1).elim
  · exact (ne_of_gt h.1 h'.1).elim
  · exact (ne_of_gt (radialInterior_interior hd h').2.2 h.2.2).elim
  · exact (ne_of_gt h.2.1 h'.2.1).elim
  · exact (ne_of_gt h.1 h'.1).elim
  · exact (ne_of_gt (radialInterior_interior hd h').1 h.1).elim
  · exact (ne_of_gt h'.1 h.1).elim
  · exact (ne_of_gt h'.1 h.1).elim
  · exact congrArg (rimSideEdge hd) (sideInterior_unique h h')

theorem rimPoint_no_open_face_edge {d : ℕ} (j : Fin (8*d)) :
    ¬ rimBottomInterior (wheelSpan d) (rimPoint j) ∧
    ¬ rimTopInterior (wheelSpan d) (rimPoint j) ∧
    ∀ i : Fin (8*d), ¬ rimSideInterior i (rimPoint j) := by
  by_cases hj : j.val+1 = 8*d
  · simp [rimPoint,hj,rimBottomInterior,rimTopInterior,rimSideInterior,triangleRight,
      triangleLower,triangleUpper]
  · have H : triangleRight (rimPoint j) = 0 := by simp [rimPoint,hj,triangleRight]
    refine ⟨fun h => (ne_of_gt h.1 H), fun h => (ne_of_gt h.1 H), ?_⟩
    intro i he
    obtain ⟨_,_,_,h₁,h₂⟩ := he
    simp only [rimPoint,hj,ite_false] at h₁ h₂
    unfold wheelY at h₁ h₂
    have H₁ : (i.val:ℝ) < j.val := by linarith
    have H₂ : (j.val:ℝ) < (i.val:ℝ)+1 := by linarith
    have ha : i.val < j.val := by exact_mod_cast H₁
    have hb : j.val < i.val+1 := by exact_mod_cast H₂
    omega

theorem wheel_point_interior_or_rim {d : ℕ} (hd : 0 < d) (v : WheelV d) :
    triangleOpen (wheelSpan d) (wheelPoint v) ∨ ∃ i, v = rimVertex hd i ∧ wheelPoint v = rimPoint i := by
  rcases v with u | ⟨i,q⟩
  · left
    have H := wheelSpan_pos hd
    simp only [wheelPoint,triangleOpen,triangleRight,triangleLower,triangleUpper]
    refine ⟨by linarith,by linarith,by linarith⟩
  · by_cases h : q.val+1 = d
    · have he : q = (⟨d-1,by omega⟩ : Fin d) := Fin.ext (by change q.val = d-1; omega)
      rw [he]
      exact Or.inr ⟨i,rfl,wheelPoint_rim hd i⟩
    · left
      apply triangle_dil_interior (wheelSpan_pos hd) (rimPoint_border i).1 (spokeRadius_pos hd q).le
      exact lt_of_le_of_ne (spokeRadius_le hd q) (fun he => h ((spokeRadius_eq_one hd q).mp he))

theorem edgeLocus_no_vertex {d : ℕ} (hd : 0 < d) {v : WheelV d} {e : Sym2 (WheelV d)}
    (h : edgeLocus hd (wheelPoint v) e) : False := by
  rcases h with ⟨i,q,_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨i,_,h⟩
  · exact radialInterior_no_vertex hd h
  all_goals
    rcases wheel_point_interior_or_rim hd v with hV | ⟨j,_,he⟩
    · first | exact ne_of_gt hV.2.1 h.2.1 | exact ne_of_gt hV.2.2 h.2.2 | exact ne_of_gt hV.1 h.1
    · rw [he] at h
      have H := rimPoint_no_open_face_edge j
      first | exact H.1 h | exact H.2.1 h | exact H.2.2 i h

/-- Straight-line embedding: distinct vertices are distinct points, no
vertex lies strictly inside an edge, and distinct open edges do not meet. -/
theorem wheel_planar_drawing {d : ℕ} (hd : 0 < d) :
    Function.Injective (wheelPoint (d:=d)) ∧
    (∀ a b v : WheelV d, (wheel d).Adj a b → ¬ OpenSegment (wheelPoint a) (wheelPoint b) (wheelPoint v)) ∧
    ∀ (a b c e : WheelV d) (P : Plane), (wheel d).Adj a b → (wheel d).Adj c e →
      OpenSegment (wheelPoint a) (wheelPoint b) P →
      OpenSegment (wheelPoint c) (wheelPoint e) P → s(a,b) = s(c,e) := by
  refine ⟨wheelPoint_injective hd, ?_, ?_⟩
  · intro a b v h h'
    exact edgeLocus_no_vertex hd (edge_in_locus hd h h')
  · intro a b c e P h h' hP hP'
    exact edgeLocus_unique hd (edge_in_locus hd h hP) (edge_in_locus hd h' hP')

#print axioms wheel_planar_drawing
end KiwiLean.Wave5_7
