module

public import KiwiLean.P5a.Lis

/-! Deterministic allocation of ordered forests. The reserve is a suffix in
traversal order, so its descendants lie after all vertices already used. -/

@[expose] public section

namespace KiwiLean.P5a.Forest

/-- An ordered rooted tree with a finite list of children. -/
inductive Tree where
  | node (children : List Tree)

/-- The depths encountered by preorder traversal of a forest. -/
def preorder : List Tree → List ℕ
  | [] => []
  | .node cs :: ts => 0 :: ((preorder cs).map (1 + ·) ++ preorder ts)

@[simp] theorem preorder_append (f g : List Tree) :
    preorder (f ++ g) = preorder f ++ preorder g := by
  induction f with
  | nil => simp [preorder]
  | cons t f ih =>
    cases t
    simp [preorder, ih, List.append_assoc]

/-- One generation, in the order in which the children occur. -/
def children (f : List Tree) : List Tree := f.flatMap fun | .node cs => cs

/-- The ordered forest of subtrees whose roots have depth `a`. -/
def generation : ℕ → List Tree → List Tree
  | 0, f => f
  | a + 1, f => generation a (children f)

@[simp] theorem generation_append (a : ℕ) (f g : List Tree) :
    generation a (f ++ g) = generation a f ++ generation a g := by
  induction a generalizing f g with
  | zero => rfl
  | succ a ih =>
    rw [generation, generation, generation]
    unfold children
    rw [List.flatMap_append, ih]

theorem generation_add (a b : ℕ) (f : List Tree) :
    generation (a + b) f = generation b (generation a f) := by
  induction a generalizing f with
  | zero => simp [generation]
  | succ a ih => rw [Nat.succ_add, generation, generation, ih]

theorem generation_suffix {g f : List Tree} (h : g <:+ f) (a : ℕ) :
    generation a g <:+ generation a f := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨generation a r, (generation_append a r g).symm⟩

private theorem preorder_children (f : List Tree) :
    ((preorder (children f)).map (1 + ·)).Sublist (preorder f) := by
  induction f with
  | nil => simp [children, preorder]
  | cons t f ih =>
    cases t with
    | node cs =>
      rw [show children (.node cs :: f) = cs ++ children f by simp [children],
        preorder_append, List.map_append, preorder]
      exact List.Sublist.cons _ (ih.append_left _)

/-- Restoring absolute depths embeds the descendant traversal in the
original traversal. -/
theorem preorder_generation (a : ℕ) (f : List Tree) :
    ((preorder (generation a f)).map (a + ·)).Sublist (preorder f) := by
  induction a generalizing f with
  | zero => simp [generation]
  | succ a ih =>
    have h := ((ih (children f)).map (1 + ·)).trans (preorder_children f)
    rw [List.map_map] at h
    rwa [generation, show (fun i => a + 1 + i) = (fun i => 1 + i) ∘ (a + ·) by
      funext i; simp only [Function.comp_apply]; omega]

/-- A weakly increasing selection at depths strictly below `w`. -/
structure Selection (w : ℕ) (f : List Tree) (s : List ℕ) : Prop where
  order : s.Sublist (preorder f)
  sorted : s.Pairwise (· ≤ ·)
  height : ∀ i ∈ s, i < w

variable {a b w : ℕ} {f g : List Tree} {s t : List ℕ}

/-- Use the early trees for the first depth interval and reserve the last
trees for the next interval. The latter interval starts at absolute depth `a`. -/
theorem Selection.concat (hs : Selection a f s) (ht : Selection b (generation a g) t) :
    Selection (a + b) (f ++ g) (s ++ t.map (a + ·)) := by
  constructor
  · rw [preorder_append]
    exact hs.order.append ((ht.order.map _).trans (preorder_generation a g))
  · refine List.pairwise_append.mpr ⟨hs.sorted, List.pairwise_map.mpr ?_, ?_⟩
    · exact ht.sorted.imp fun h => Nat.add_le_add_left h a
    · intro i hi j hj
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      exact (hs.height i hi).le.trans (Nat.le_add_right _ _)
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (hs.height i hi).trans_le (Nat.le_add_right _ _)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
      exact Nat.add_lt_add_left (ht.height k hk) a

def lengths (w : ℕ) (f : List Tree) : Set ℕ :=
  {n | ∃ s : List ℕ, Selection w f s ∧ s.length = n}

/-- Maximum number of vertices selectable in preorder below height `w`. -/
noncomputable def score (w : ℕ) (f : List Tree) : ℕ := sSup (lengths w f)

private theorem lengths_bdd (w : ℕ) (f : List Tree) : BddAbove (lengths w f) := by
  refine ⟨(preorder f).length, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hs.order.length_le

theorem Selection.le_score (hs : Selection w f s) : s.length ≤ score w f :=
  le_csSup (lengths_bdd w f) ⟨s, hs, rfl⟩

theorem score_attained (w : ℕ) (f : List Tree) :
    ∃ s, Selection w f s ∧ s.length = score w f := by
  have h : (lengths w f).Nonempty := ⟨0, [], ⟨by simp, by simp, by simp⟩, rfl⟩
  exact Nat.sSup_mem h (lengths_bdd w f)

/-- The full list of roots can always be used at depth zero. -/
theorem root_selection (hw : 0 < w) (f : List Tree) :
    Selection w f (List.replicate f.length 0) := by
  constructor
  · induction f with
    | nil => simp [preorder]
    | cons t f ih =>
      cases t
      rw [List.length_cons, List.replicate_succ, preorder]
      exact List.Sublist.cons_cons _ (ih.trans (List.sublist_append_right _ _))
  · exact List.pairwise_replicate.mpr (.inr le_rfl)
  · intro i hi
    have := (List.mem_replicate.mp hi).2
    exact this.trans_lt hw

theorem roots_le_score (hw : 0 < w) (f : List Tree) : f.length ≤ score w f := by
  simpa only [List.length_replicate] using (root_selection hw f).le_score

theorem score_concat (a b : ℕ) (f g : List Tree) :
    score a f + score b (generation a g) ≤ score (a + b) (f ++ g) := by
  obtain ⟨s, hs, hs'⟩ := score_attained a f
  obtain ⟨t, ht, ht'⟩ := score_attained b (generation a g)
  simpa only [List.length_append, List.length_map, hs', ht'] using (hs.concat ht).le_score

/-- Reserve the last `r` roots, counted from the end of traversal order. -/
theorem score_split (a b r : ℕ) (f : List Tree) :
    score a (f.take (f.length - r)) + score b (generation a (f.drop (f.length - r))) ≤
      score (a + b) f := by
  simpa only [List.take_append_drop] using
    score_concat a b (f.take (f.length - r)) (f.drop (f.length - r))

/-- After a reserve decision on any active suffix, the next active trees
again form a suffix of the whole generation. -/
theorem active_suffix {d : ℕ} (h : f <:+ generation d g) (a r : ℕ) :
    generation a (f.drop (f.length - r)) <:+ generation (d + a) g := by
  rw [generation_add]
  exact generation_suffix ((List.drop_suffix _ _).trans h) a

/-- A list of reserve counts, one per depth interval of width `a`, determines
the ordered list of forests on which to solve the subproblems. -/
def allocate (a : ℕ) : List ℕ → List Tree → List (List Tree)
  | [], _ => []
  | r :: rs, f => f.take (f.length - r) ::
      allocate a rs (generation a (f.drop (f.length - r)))

theorem score_allocate (a : ℕ) (rs : List ℕ) (f : List Tree) :
    ((allocate a rs f).map (score a)).sum ≤ score (rs.length * a) f := by
  induction rs generalizing f with
  | nil => simp [allocate]
  | cons r rs ih =>
    rw [allocate, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (rs.length * a) a]
    exact (Nat.add_le_add le_rfl (ih _)).trans (score_split a _ r f)

private theorem sublist_le_lis {n : ℕ} {x : ℕ → ℝ} {v : List ℝ}
    (h : v.Sublist ((List.range n).map (walk x))) (hs : v.Pairwise (· ≤ ·)) :
    v.length ≤ lis n x := by
  obtain ⟨u, hu, rfl⟩ := List.sublist_map_iff.mp h
  have ht : u.Pairwise (· < ·) := List.Pairwise.sublist hu List.pairwise_lt_range
  rw [List.length_map, ← List.toFinset_card_of_nodup ht.nodup]
  apply card_le_lis
  · intro i hi
    exact Finset.mem_range.mpr (List.mem_range.mp (hu.subset (List.mem_toFinset.mp hi)))
  intro i hi j hj hij
  obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.mp hi)
  obtain ⟨b, rfl⟩ := List.get_of_mem (List.mem_toFinset.mp hj)
  rcases lt_trichotomy a b with hlt | rfl | hlt
  · exact List.pairwise_iff_get.mp (List.pairwise_map.mp hs) a b hlt
  · exact le_rfl
  · exact False.elim ((not_lt_of_ge hij) (List.pairwise_iff_get.mp ht b a hlt))

/-- A preorder realized by walk positions transfers its forest score to the
walk. For positive excursions the realizing times are the starts of up-steps. -/
theorem score_le_lis {x : ℕ → ℝ} {n : ℕ}
    (h : ((preorder f).map (Nat.cast : ℕ → ℝ)).Sublist ((List.range n).map (walk x)))
    (w : ℕ) : score w f ≤ lis n x := by
  obtain ⟨s, hs, he⟩ := score_attained w f
  have hsub := (hs.order.map _).trans h
  have hsorted : (s.map (Nat.cast : ℕ → ℝ)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (hs.sorted.imp fun hle => Nat.cast_le.mpr hle)
  rw [← he, ← List.length_map (f := (Nat.cast : ℕ → ℝ))]
  exact sublist_le_lis hsub hsorted

/-- The positive excursions encoded by a forest. Every vertex contributes
one up-step on entry and one down-step after the last child returns. -/
def contour : List Tree → List ℝ
  | [] => []
  | .node cs :: ts => 1 :: (contour cs ++ (-1) :: contour ts)

private theorem trace_split (x : ℕ → ℝ) (k : ℕ) (f g : List Tree) :
    (List.range' k (contour (.node f :: g)).length).map x =
      x k :: ((List.range' (k + 1) (contour f).length).map x ++
        x (k + 1 + (contour f).length) ::
        (List.range' (k + 1 + (contour f).length + 1) (contour g).length).map x) := by
  rw [contour, List.length_cons, List.length_append, List.length_cons, List.range'_succ,
    ← List.range'_append_1, List.range'_succ, List.map_cons, List.map_append, List.map_cons]

/-- Starting at an arbitrary offset, a full contour returns to the initial
level. The positions before its up-steps realize the shifted preorder. -/
theorem contour_positions (x : ℕ → ℝ) (k : ℕ) (f : List Tree)
    (h : (List.range' k (contour f).length).map x = contour f) :
    walk x (k + (contour f).length) = walk x k ∧
    ((preorder f).map (fun i : ℕ => walk x k + i)).Sublist
      ((List.range' k (contour f).length).map (walk x)) := by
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
        Nat.cast_zero, add_zero]
      rw [hr] at hts
      rw [step, hup] at hcs
      have he : (fun i : ℕ => walk x k + (i : ℝ)) ∘ (1 + ·) =
          (fun i : ℕ => walk x k + 1 + i) := by
        funext i
        simp [add_assoc]
      rw [he]
      exact List.Sublist.cons_cons _ (hcs.append (List.Sublist.cons _ hts))

/-- When the increment prefix encodes the forest, every score it supplies
is achievable by the original walk. -/
theorem score_le_lis_contour {n : ℕ} {x : ℕ → ℝ} (hn : (contour f).length ≤ n)
    (h : (List.range (contour f).length).map x = contour f) (w : ℕ) :
    score w f ≤ lis n x := by
  apply score_le_lis (f := f)
  refine List.Sublist.trans ?_ ((List.range_sublist.mpr hn).map (walk x))
  rw [List.range_eq_range'] at h ⊢
  simpa only [show walk x 0 = 0 by simp [walk], zero_add] using (contour_positions x 0 f h).2

/-- Realization by completed positive excursions within the interval
`[k,n)`. The gaps between them may contain unselected negative excursions. -/
inductive Realized (x : ℕ → ℝ) (n : ℕ) : ℕ → List Tree → Prop where
  | nil (k : ℕ) : Realized x n k []
  | cons {k i : ℕ} {t : Tree} {ts : List Tree}
      (start : k ≤ i) (zero : walk x i = 0) (finish : i + (contour [t]).length ≤ n)
      (steps : (List.range' i (contour [t]).length).map x = contour [t])
      (rest : Realized x n (i + (contour [t]).length) ts) :
      Realized x n k (t :: ts)

theorem Realized.positions {x : ℕ → ℝ} {k n : ℕ} (h : Realized x n k f) :
    ((preorder f).map (Nat.cast : ℕ → ℝ)).Sublist
      ((List.range' k (n - k)).map (walk x)) := by
  induction h with
  | nil => simp [preorder]
  | @cons k i t ts start zero finish steps _ ih =>
    have hsub := (contour_positions x i [t] steps).2
    simp only [zero, zero_add] at hsub
    have he : List.range' k (n - k) =
        List.range' k (i - k) ++
          (List.range' i (contour [t]).length ++
            List.range' (i + (contour [t]).length) (n - (i + (contour [t]).length))) := by
      rw [List.range'_append_1, show n - k =
        (i - k) + ((contour [t]).length + (n - (i + (contour [t]).length))) by omega,
        ← List.range'_append_1, Nat.add_sub_of_le start]
    rw [show t :: ts = [t] ++ ts by rfl, preorder_append, List.map_append, he, List.map_append,
      List.map_append]
    exact (hsub.append ih).trans (List.sublist_append_right _ _)

theorem Realized.score_le {x : ℕ → ℝ} {n : ℕ} (h : Realized x n 0 f) (w : ℕ) :
    score w f ≤ lis n x := by
  apply score_le_lis (f := f)
  rw [List.range_eq_range']
  exact h.positions

end KiwiLean.P5a.Forest
