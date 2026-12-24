import KiwiLean.P5a.SpreadGrowth

/-! A selected preorder vertex really marks an upward crossing, not
just a visit. Both the level and the increment are recorded. -/
namespace KiwiLean.P5a.Forest.Spread
noncomputable section

variable {f : List Tree} {s : List Bool}

private theorem trace_split {α : Type*} (x : ℕ → α) (k : ℕ) (f g : List Tree) :
    (List.range' k (contour (.node f :: g)).length).map x =
      x k :: ((List.range' (k + 1) (contour f).length).map x ++
        x (k + 1 + (contour f).length) ::
        (List.range' (k + 1 + (contour f).length + 1) (contour g).length).map x) := by
  rw [contour, List.length_cons, List.length_append, List.length_cons, List.range'_succ,
    ← List.range'_append_1, List.range'_succ, List.map_cons, List.map_append, List.map_cons]

/-- Starting at an arbitrary offset, a full contour returns to the initial
level. The positions before its up-steps realize the shifted preorder. -/
theorem contour_starts (x : ℕ → ℝ) (k : ℕ) (f : List Tree)
    (h : (List.range' k (contour f).length).map x = contour f) :
    walk x (k + (contour f).length) = walk x k ∧
    ((preorder f).map (fun i : ℕ => (walk x k + i, (1:ℝ)))).Sublist
      ((List.range' k (contour f).length).map (fun i ↦ (walk x i,x i))) := by
  have step (i : ℕ) : walk x (i + 1) = walk x i + x i := Finset.sum_range_succ x i
  induction f using preorder.induct generalizing k with
  | case1 => simp [contour, preorder]
  | case2 cs ts ihc iht =>
    rw [trace_split, contour] at h
    obtain ⟨hup, htail⟩ := List.cons.inj h
    obtain ⟨hc, hrest⟩ := List.append_inj htail (by simp)
    obtain ⟨hdown, ht⟩ := List.cons.inj hrest
    obtain ⟨hcr, hcs⟩ := ihc _ hc
    obtain ⟨htr, hts⟩ := iht _ ht
    have hr : walk x (k + 1 + (contour cs).length + 1) = walk x k := by
      rw [step, hdown, hcr, step, hup]
      simp
    constructor
    · rw [contour, List.length_cons, List.length_append, List.length_cons,
        show k + ((contour cs).length + ((contour ts).length + 1) + 1) =
          k + 1 + (contour cs).length + 1 + (contour ts).length by omega, htr, hr]
    · rw [trace_split, preorder, List.map_cons, List.map_append, List.map_map,
        Nat.cast_zero, add_zero,hup]
      rw [hr] at hts
      rw [step, hup] at hcs
      have he : (fun i : ℕ => (walk x k + (i : ℝ),(1:ℝ))) ∘ (1 + ·) =
          (fun i : ℕ => (walk x k + 1 + i,(1:ℝ))) := by
        funext i
        simp [add_assoc]
      rw [he]
      exact List.Sublist.cons_cons _ (hcs.append (List.Sublist.cons _ hts))

private theorem negative_contour_return (x : ℕ → ℝ) (k : ℕ) (f : List Tree)
    (hx : (List.range' k (contour f).length).map x = (contour f).map Neg.neg) :
    walk x (k + (contour f).length) = walk x k := by
  have h₁ : (List.range' k (contour f).length).map (fun i => -x i) = contour f := by
    simpa [Function.comp_def] using congrArg (List.map Neg.neg) hx
  have h₂ := (contour_positions _ _ _ h₁).1
  simpa only [walk, Finset.sum_neg_distrib, neg_inj] using h₂

/-- While negative excursions are skipped, their endpoints restore the
initial walk position, so all positive roots start at the same height. -/
theorem positive_starts {x : ℕ → ℝ} {k : ℕ}
    (hs : s.length = f.length)
    (hx : (List.range' k (contour f).length).map x = signedContour f s) :
    ((preorder (positiveTrees f s)).map (fun i : ℕ => (walk x k + i, (1:ℝ)))).Sublist
      ((List.range' k (contour f).length).map (fun i ↦ (walk x i,x i))) := by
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
      · obtain ⟨hr, hp⟩ := contour_starts x k [t] h₁
        rw [hr] at hrest
        simp only [positiveTrees, ↓reduceIte]
        rw [← List.singleton_append, preorder_append, List.map_append]
        exact hp.append hrest


def Witness (B a n : ℕ) (x : ℕ → ℝ) (u : List ℕ) : Prop :=
  (u.map (fun i : ℕ ↦ ((i:ℝ),(1:ℝ)))).Sublist
    ((List.range n).map (fun j ↦ (walk x j,x j))) ∧
  u.Pairwise (· ≤ ·) ∧ (∀ i ∈ u, i < a) ∧ (∀ i, u.count i ≤ B) ∧ u.length ≤ B*a

theorem packed_witness {B a n : ℕ} {x : ℕ → ℝ} {u : List ℕ}
    (hs : s.length = f.length) (hn : (contour f).length ≤ n)
    (hx : (List.range (contour f).length).map x = signedContour f s)
    (hu : Packed B a (positiveTrees f s) u) : Witness B a n x u := by
  refine ⟨?_,hu.sel.sorted,hu.sel.height,hu.slots,hu.cap⟩
  refine (hu.sel.order.map (fun i : ℕ ↦ ((i:ℝ),(1:ℝ)))).trans (List.Sublist.trans ?_
    ((List.range_sublist.mpr hn).map (fun j ↦ (walk x j,x j))))
  rw [List.range_eq_range'] at hx ⊢
  simpa only [show walk x 0 = 0 by simp [walk],zero_add] using positive_starts hs hx

theorem signed_witness {n : ℕ} {x : ℕ → ℝ}
    (hs : s.length = f.length) (hn : (contour f).length ≤ n)
    (hx : (List.range (signedContour f s).length).map x = signedContour f s) (B a : ℕ) :
    ∃ u v, Witness B a n x u ∧ Witness B a n (-x) v ∧ best B a f = u.length + v.length := by
  rw [signedContour_length hs] at hx
  have hy : (List.range (contour f).length).map (-x) = signedContour f (s.map Bool.not) := by
    rw [signedContour_not,← hx,List.map_map]
    rfl
  obtain ⟨l,hl,he⟩ := attained B a f
  obtain ⟨u,v,hu,hv,hu',hv',hlen⟩ := split_preorder hs hl.sel.order
  refine ⟨u,v,packed_witness hs hn hx ?_,packed_witness (by simpa using hs :
    (s.map Bool.not).length = f.length) hn hy ?_,he.symm.trans hlen⟩
  · exact ⟨⟨hu',hl.sel.sorted.sublist hu,fun i hi ↦ hl.sel.height i (hu.subset hi)⟩,
      fun i ↦ (hu.count_le i).trans (hl.slots i),hu.length_le.trans hl.cap⟩
  · exact ⟨⟨hv',hl.sel.sorted.sublist hv,fun i hi ↦ hl.sel.height i (hv.subset hi)⟩,
      fun i ↦ (hv.count_le i).trans (hl.slots i),hv.length_le.trans hl.cap⟩

#print axioms signed_witness
end
end KiwiLean.P5a.Forest.Spread