module

public import KiwiLean.P5a.Concatenate

/-! Replace the subtrees at a fixed generation of an ordered forest.
The list of replacements is read in preorder. -/
@[expose] public section
namespace KiwiLean.P5a.Forest

/-- Substitute `g` for the generation at depth `a` of `f`. The intended
input has one replacement per vertex of that generation. -/
def graft : ℕ → List Tree → List Tree → List Tree
  | 0, _, g => g
  | _+1, [], _ => []
  | a+1, .node cs :: ts, g =>
    let n := (generation a cs).length
    .node (graft a cs (g.take n)) :: graft (a+1) ts (g.drop n)

variable {a : ℕ} {f g : List Tree}

@[simp] theorem generation_nil (a : ℕ) : generation a [] = [] := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem generation_cons (a : ℕ) (cs ts : List Tree) :
    generation (a+1) (.node cs :: ts) = generation a cs ++ generation (a+1) ts := by
  rw [generation, show children (.node cs :: ts) = cs ++ children ts by simp [children],
    generation_append, generation]

theorem graft_length (hl : g.length = (generation a f).length) :
    (graft a f g).length = f.length := by
  induction a, f, g using graft.induct with
  | case1 => simpa only [graft, generation] using hl
  | case2 => simp [graft]
  | case3 a cs ts g n _ ih =>
    rw [generation_cons, List.length_append] at hl
    rw [graft, List.length_cons, List.length_cons, ih (by rw [List.length_drop]; unfold n; omega)]

theorem generation_graft (hl : g.length = (generation a f).length) :
    generation a (graft a f g) = g := by
  induction a, f, g using graft.induct with
  | case1 => simp [graft,generation]
  | case2 _ g =>
    rw [generation_nil] at hl
    simp [graft, List.eq_nil_of_length_eq_zero (show g.length = 0 from hl)]
  | case3 a cs ts g n ihc iht =>
    rw [generation_cons, List.length_append] at hl
    rw [graft, generation_cons, ihc (by rw [List.length_take]; unfold n; omega),
      iht (by rw [List.length_drop]; unfold n; omega), List.take_append_drop]

/-- A split of the original forest determines the corresponding split
of the replacements by the generation sizes. -/
theorem graft_append (hl : g.length = (generation a f).length) (f' g' : List Tree) :
    graft a (f ++ f') (g ++ g') = graft a f g ++ graft a f' g' := by
  induction a, f, g using graft.induct with
  | case1 => simp [graft]
  | case2 _ g =>
    rw [generation_nil] at hl
    simp [graft, List.eq_nil_of_length_eq_zero (show g.length = 0 from hl)]
  | case3 a cs ts g n _ ih =>
    rw [generation_cons, List.length_append] at hl
    have hle : (generation a cs).length ≤ g.length := by omega
    rw [List.cons_append, graft, graft.eq_3, List.cons_append,
      List.take_append_of_le_length hle, List.drop_append_of_le_length hle,
      ih (by rw [List.length_drop]; unfold n; omega)]

/-- Grafting leaves the entire traversal strictly above the boundary
unchanged, including the relative order of the selected vertices. -/
theorem preorder_graft (a : ℕ) (f g : List Tree) :
    (preorder (graft a f g)).filter (· < a) = (preorder f).filter (· < a) := by
  induction a, f, g using graft.induct with
  | case1 => simp
  | case2 => simp [graft]
  | case3 a cs ts g n ihc iht =>
    have he : (fun i : ℕ => decide (i < a+1)) ∘ (1 + ·) = fun i => decide (i < a) := by
      funext i
      simp [Function.comp_apply, Nat.add_comm 1]
    unfold n at ihc iht
    simp only [graft, preorder, List.filter_cons, List.filter_append, List.filter_map, he, Nat.succ_eq_add_one, ihc, iht]

theorem score_graft (a : ℕ) (f g : List Tree) : score a (graft a f g) = score a f := by
  have hsel (s : List ℕ) (hf : ∀ i ∈ s, i < a) :
      s.Sublist (preorder (graft a f g)) ↔ s.Sublist (preorder f) := by
    have he : s.filter (· < a) = s := List.filter_eq_self.mpr
      (fun i hi => decide_eq_true (hf i hi))
    constructor
    · intro hs
      have h := hs.filter (· < a)
      rw [he, preorder_graft] at h
      exact h.trans List.filter_sublist
    · intro hs
      have h := hs.filter (· < a)
      rw [he, ← preorder_graft a f g] at h
      exact h.trans List.filter_sublist
  apply le_antisymm
  · obtain ⟨s, hs, he⟩ := score_attained a (graft a f g)
    exact he.ge.trans (Selection.le_score ⟨(hsel s hs.height).mp hs.order, hs.sorted, hs.height⟩)
  · obtain ⟨s, hs, he⟩ := score_attained a f
    exact he.ge.trans (Selection.le_score ⟨(hsel s hs.height).mpr hs.order, hs.sorted, hs.height⟩)

end KiwiLean.P5a.Forest
