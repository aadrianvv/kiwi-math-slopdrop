module

public import KiwiLean.P5a.Concatenate

/-! # The two signed walks of a forest

Each root is traversed as either a positive or a negative excursion.
Reversing all signs lets the two walks together realize any monotone
selection in preorder. -/

@[expose] public section
namespace KiwiLean.P5a.Forest

/-- Assign one sign to each root, stopping at the end of either list. -/
def signedContour : List Tree → List Bool → List ℝ
  | [], _ => []
  | _ :: _, [] => []
  | t :: ts, b :: bs =>
    (if b then contour [t] else (contour [t]).map Neg.neg) ++ signedContour ts bs

variable {f : List Tree} {s : List Bool} {z : ℝ}

theorem contour_cons_eq (t : Tree) (ts : List Tree) :
    contour (t :: ts) = contour [t] ++ contour ts := by
  cases t
  simp [contour]

theorem signedContour_length (hs : s.length = f.length) :
    (signedContour f s).length = (contour f).length := by
  induction f generalizing s with
  | nil => simp [signedContour, contour]
  | cons t ts ih =>
    cases s with
    | nil => simp at hs
    | cons b bs =>
      rw [signedContour, List.length_append, contour_cons_eq t ts, List.length_append,
        ih (by simpa using hs)]
      cases b <;> simp

theorem signedContour_not (f : List Tree) (s : List Bool) :
    signedContour f (s.map Bool.not) = (signedContour f s).map Neg.neg := by
  induction f generalizing s with
  | nil => simp [signedContour]
  | cons t ts ih =>
    cases s with
    | nil => simp [signedContour]
    | cons b bs =>
      cases b <;> simp [signedContour, ih, List.map_map]

theorem contour_unit_step (hz : z ∈ contour f) : z = 1 ∨ z = -1 := by
  induction f using preorder.induct with
  | case1 => simp [contour] at hz
  | case2 cs ts ihc iht =>
    simp only [contour, List.mem_cons, List.mem_append] at hz
    rcases hz with h | h | h | h
    · exact .inl h
    · exact ihc h
    · exact .inr h
    · exact iht h

theorem signedContour_step (hz : z ∈ signedContour f s) : z = 1 ∨ z = -1 := by
  induction f generalizing s with
  | nil => simp [signedContour] at hz
  | cons t ts ih =>
    cases s with
    | nil => simp [signedContour] at hz
    | cons b bs =>
      rw [signedContour, List.mem_append] at hz
      rcases hz with hz | hz
      · split at hz
        · exact contour_unit_step hz
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
        rcases contour_unit_step hv with rfl | rfl <;> simp
      · exact ih hz

/-- The positive excursions of a signed forest, in traversal order. -/
def positiveTrees : List Tree → List Bool → List Tree
  | [], _ => []
  | _ :: _, [] => []
  | t :: ts, b :: bs =>
    if b then t :: positiveTrees ts bs else positiveTrees ts bs

/-- Partition the selected depths according to the sign of their root.
Both pieces remain sublists of the original selection, preserving weak
monotonicity even when the same depth occurs at several different roots. -/
theorem split_preorder {l : List ℕ} (hs : s.length = f.length)
    (hl : l.Sublist (preorder f)) :
    ∃ u v : List ℕ, u.Sublist l ∧ v.Sublist l ∧
      u.Sublist (preorder (positiveTrees f s)) ∧
      v.Sublist (preorder (positiveTrees f (s.map Bool.not))) ∧
      l.length = u.length + v.length := by
  induction f generalizing s l with
  | nil =>
    simp [preorder] at hl
    exact ⟨[], [], by simp [hl]⟩
  | cons t ts ih =>
    cases s with
    | nil => simp at hs
    | cons b bs =>
      rw [← List.singleton_append, preorder_append] at hl
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.mp hl
      obtain ⟨u, v, hu, hv, hu', hv', he⟩ := ih (s := bs) (by simpa using hs) h₂
      cases b
      · refine ⟨u, l₁ ++ v, hu.trans (List.sublist_append_right _ _), hv.append_left _,
          hu', ?_, ?_⟩
        · simp only [List.map_cons, Bool.not_false, positiveTrees, ↓reduceIte]
          rw [← List.singleton_append, preorder_append]
          exact h₁.append hv'
        · rw [List.length_append, List.length_append]; omega
      · refine ⟨l₁ ++ u, v, hu.append_left _, hv.trans (List.sublist_append_right _ _),
          ?_, hv', ?_⟩
        · simp only [positiveTrees, ↓reduceIte]
          rw [← List.singleton_append, preorder_append]
          exact h₁.append hu'
        · rw [List.length_append, List.length_append]; omega

theorem score_split_signs (hs : s.length = f.length) (a : ℕ) :
    score a f ≤ score a (positiveTrees f s) + score a (positiveTrees f (s.map Bool.not)) := by
  obtain ⟨l, hl, he⟩ := score_attained a f
  obtain ⟨u, v, hu, hv, hu', hv', hlen⟩ := split_preorder hs hl.order
  have h₁ : Selection a (positiveTrees f s) u :=
    ⟨hu', hl.sorted.sublist hu, fun i hi => hl.height i (hu.subset hi)⟩
  have h₂ : Selection a (positiveTrees f (s.map Bool.not)) v :=
    ⟨hv', hl.sorted.sublist hv, fun i hi => hl.height i (hv.subset hi)⟩
  rw [← he, hlen]
  exact Nat.add_le_add h₁.le_score h₂.le_score

private theorem negative_contour_return (x : ℕ → ℝ) (k : ℕ) (f : List Tree)
    (hx : (List.range' k (contour f).length).map x = (contour f).map Neg.neg) :
    walk x (k + (contour f).length) = walk x k := by
  have h₁ : (List.range' k (contour f).length).map (fun i => -x i) = contour f := by
    simpa [Function.comp_def] using congrArg (List.map Neg.neg) hx
  have h₂ := (contour_positions _ _ _ h₁).1
  simpa only [walk, Finset.sum_neg_distrib, neg_inj] using h₂

/-- While negative excursions are skipped, their endpoints restore the
initial walk position, so all positive roots start at the same height. -/
theorem positiveTrees_positions {x : ℕ → ℝ} {k : ℕ}
    (hs : s.length = f.length)
    (hx : (List.range' k (contour f).length).map x = signedContour f s) :
    ((preorder (positiveTrees f s)).map (fun i : ℕ => walk x k + i)).Sublist
      ((List.range' k (contour f).length).map (walk x)) := by
  induction f generalizing k s with
  | nil => simp [positiveTrees, preorder]
  | cons t ts ih =>
    cases s with
    | nil => simp at hs
    | cons b bs =>
      rw [signedContour] at hx
      rw [contour_cons_eq, List.length_append, ← List.range'_append_1, List.map_append] at hx ⊢
      obtain ⟨h₁,h₂⟩ := List.append_inj hx (by cases b <;> simp)
      have hrest := ih (by simpa using hs : bs.length = ts.length) h₂
      cases b
      · have hr := negative_contour_return x k [t] h₁
        rw [hr] at hrest
        exact hrest.trans (List.sublist_append_right _ _)
      · obtain ⟨hr, hp⟩ := contour_positions x k [t] h₁
        rw [hr] at hrest
        simp only [positiveTrees, ↓reduceIte]
        rw [← List.singleton_append, preorder_append, List.map_append]
        exact hp.append hrest

theorem positiveTrees_score_le {n : ℕ} {x : ℕ → ℝ}
    (hs : s.length = f.length) (hn : (contour f).length ≤ n)
    (hx : (List.range (contour f).length).map x = signedContour f s) (a : ℕ) :
    score a (positiveTrees f s) ≤ lis n x := by
  apply score_le_lis (f := positiveTrees f s)
  refine List.Sublist.trans ?_ ((List.range_sublist.mpr hn).map (walk x))
  rw [List.range_eq_range'] at hx ⊢
  simpa only [show walk x 0 = 0 by simp [walk], zero_add] using positiveTrees_positions hs hx

/-- The two walks may continue arbitrarily after the common contour length. -/
theorem score_le_lis_signedContour {n : ℕ} {x y : ℕ → ℝ}
    (hs : s.length = f.length) (hn : (contour f).length ≤ n)
    (hx : (List.range (contour f).length).map x = signedContour f s)
    (hy : (List.range (contour f).length).map y = signedContour f (s.map Bool.not)) (a : ℕ) :
    score a f ≤ lis n x + lis n y := by
  have hs' : (s.map Bool.not).length = f.length := by simpa using hs
  exact (score_split_signs hs a).trans
    (Nat.add_le_add (positiveTrees_score_le hs hn hx a) (positiveTrees_score_le hs' hn hy a))

end KiwiLean.P5a.Forest
