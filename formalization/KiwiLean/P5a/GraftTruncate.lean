module
public import KiwiLean.P5a.Graft

/-! Decomposition of a forest into its truncation and the ordered forest of
subtrees rooted at the cut, for identifying laws of grafted forests. -/
@[expose] public section
namespace KiwiLean.P5a.Forest

open Query (Grid)

variable {a : ℕ} {f g : List Tree}

@[simp] theorem graft_self (a : ℕ) (f : List Tree) : graft a f (generation a f) = f := by
  induction f using preorder.induct generalizing a with
  | case1 => cases a <;> simp [graft, generation_nil]
  | case2 cs ts ihc iht =>
    cases a with
    | zero => simp [graft, generation]
    | succ a => rw [generation_cons, graft, List.take_left, List.drop_left, ihc, iht]

theorem graft_twice (hl : g.length = (generation a f).length) (t : List Tree) :
    graft a (graft a f g) t = graft a f t := by
  induction a, f, g using graft.induct generalizing t with
  | case1 => simp [graft]
  | case2 => simp [graft]
  | case3 a cs ts g n ihc iht =>
    rw [generation_cons, List.length_append] at hl
    have hc : (g.take n).length = (generation a cs).length := by
      rw [List.length_take]; unfold n; omega
    have ht : (g.drop n).length = (generation (a+1) ts).length := by
      rw [List.length_drop]; unfold n; omega
    rw [graft, graft, generation_graft hc, hc, ihc hc, iht ht, graft]

/-- Cut just after generation `a` so that the vertices at depth `a`
remain present as leaves. -/
def truncate (a : ℕ) (f : List Tree) : List Tree :=
  graft a f (List.replicate (generation a f).length (.node []))

@[simp] theorem generation_truncate (a : ℕ) (f : List Tree) :
    generation a (truncate a f) = List.replicate (generation a f).length (.node []) :=
  generation_graft (by simp)

@[simp] theorem truncate_length (a : ℕ) (f : List Tree) :
    (truncate a f).length = f.length := graft_length (by simp)

@[simp] theorem score_truncate (a : ℕ) (f : List Tree) :
    score a (truncate a f) = score a f := score_graft _ _ _

@[simp] theorem graft_truncate (a : ℕ) (f t : List Tree) :
    graft a (truncate a f) t = graft a f t := graft_twice (by simp) _

theorem truncate_graft (hl : g.length = (generation a f).length) :
    truncate a (graft a f g) = truncate a f := by
  unfold truncate
  rw [generation_graft hl, hl, graft_twice hl]

/-- Equality with a given forest is equivalent to two constraints,
one for the front segment and one for its continuation. -/
theorem graft_eq_iff (hl : g.length = (generation a f).length) (t : List Tree) :
    graft a f g = t ↔ truncate a f = truncate a t ∧ g = generation a t := by
  constructor
  · rintro rfl
    exact ⟨(truncate_graft hl).symm, (generation_graft hl).symm⟩
  · rintro ⟨hf, rfl⟩
    rw [← graft_truncate a f, hf, graft_truncate, graft_self]

theorem truncate_stack (a : ℕ) (X : Grid → Tree) (i k m : ℕ) :
    truncate (k*a) (stack a X i k m) = stack a X i k m := by
  suffices ∀ (i m : ℕ), ∃ n, generation (k*a) (stack a X i k m) =
      List.replicate n (.node []) by
    obtain ⟨n, hn⟩ := this i m
    unfold truncate
    rw [hn, List.length_replicate, ← hn, graft_self]
  induction k with
  | zero => intro i m; exact ⟨m, by simp [generation, stack]⟩
  | succ k ih =>
    intro i m
    rw [Nat.succ_mul, Nat.add_comm (k*a) a, generation_add, generation_stack]
    exact ih _ _

end KiwiLean.P5a.Forest
