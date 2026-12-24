import Mathlib.Order.WellQuasiOrder

/-! R408 §7. A minimal bad sequence with simultaneous control of all
strictly smaller predecessors. The measure can be arbitrary. -/

namespace KiwiLean.P25b
set_option autoImplicit false

variable {α : Type*} {r : α → α → Prop} {S T : Set α}

def Good (r : α → α → Prop) (S : Set α) : Prop :=
  ∀ f : ℕ → α, (∀ n, f n ∈ S) → ∃ i j, i < j ∧ r (f i) (f j)

def Bad (r : α → α → Prop) (S : Set α) (f : ℕ → α) : Prop :=
  (∀ n, f n ∈ S) ∧ ∀ i j, i < j → ¬r (f i) (f j)

theorem Good.mono (h : Good r S) (sub : T ⊆ S) : Good r T :=
  fun f hf => h f (fun n => sub (hf n))

theorem Good.subseq [IsPreorder α r] (h : Good r S) (f : ℕ → α) (hf : ∀ i, f i ∈ S) :
    ∃ e : ℕ ↪o ℕ, ∀ i j, i ≤ j → r (f (e i)) (f (e j)) := by
  let R (x y : S) := r x.val y.val
  let : IsPreorder S R :=
    { refl := fun x => refl_of r x.val
      trans := fun _ _ _ a b => trans_of r a b }
  have w : WellQuasiOrdered R := fun g => h (fun i => (g i).val) (fun i => (g i).property)
  exact w.exists_monotone_subseq fun i => ⟨f i,hf i⟩

theorem Good.union (h : Good r S) (k : Good r T) : Good r (S ∪ T) := by
  classical
  intro f hf
  let c (i : ℕ) := decide (f i ∈ S)
  obtain ⟨e,he⟩ := (Finite.wellQuasiOrdered (α := Bool) Eq).exists_monotone_subseq c
  have pick : (∀ i, f (e i) ∈ S) ∨ ∀ i, f (e i) ∈ T := by
    by_cases b : f (e 0) ∈ S
    · left
      intro i
      simpa only [c,decide_eq_true_eq] using (he 0 i (Nat.zero_le _)).symm.trans
        (decide_eq_true b)
    right
    intro i
    apply (hf (e i)).resolve_left
    intro a
    apply b
    simpa only [c,decide_eq_true_eq] using (he 0 i (Nat.zero_le _)).trans (decide_eq_true a)
  obtain ⟨i,j,lt,cmp⟩ := pick.elim (h (f ∘ e)) (k (f ∘ e))
  exact ⟨_,_,e.strictMono lt,cmp⟩

theorem bad_of_not_good (h : ¬Good r S) : ∃ f, Bad r S f := by
  classical
  unfold Good at h
  push Not at h
  exact h

private theorem minimal (m : α → ℕ) (h : ¬Good r S) :
    ∃ f, Bad r S f ∧ ∀ (n : ℕ) (g : ℕ → α), Bad r S g →
      (∀ i, i < n → g i = f i) → m (f n) ≤ m (g n) := by
  classical
  obtain ⟨x,b⟩ := bad_of_not_good h
  let B := {f : ℕ → α // Bad r S f}
  let C (n : ℕ) (f : B) : Set B := {g | ∀ i, i < n → g.val i = f.val i}
  have step (n : ℕ) (f : B) : ∃ g ∈ C n f, ∀ y ∈ C n f, m (g.val n) ≤ m (y.val n) := by
    obtain ⟨g,hg,lo⟩ := (measure (fun g : B => m (g.val n))).wf.has_min (C n f)
      ⟨f,fun _ _ => rfl⟩
    exact ⟨g,hg,fun y hy => le_of_not_gt (lo y hy)⟩
  choose next same least using step
  let a : ℕ → B := Nat.rec (motive := fun _ => B) ⟨x,b⟩ next
  let f (i : ℕ) := (a (i+1)).val i
  have agree (i n : ℕ) (lt : i < n) : (a n).val i = f i := by
    induction n,lt using Nat.le_induction with
    | base => rfl
    | succ n le ih => exact (same n (a n) i le).trans ih
  refine ⟨f,⟨fun i => (a (i+1)).property.1 i,?_⟩,?_⟩
  · intro i j ij e
    apply (a (j+1)).property.2 i j ij
    rwa [agree i (j+1) (by omega),agree j (j+1) (by omega)]
  · intro n g bg hg
    exact least n (a n) ⟨g,bg⟩ (fun i hi => (hg i hi).trans (agree i n hi).symm)

/-- In a minimal bad sequence, all smaller predecessors from the
same class form a wqo, even if each single term has infinitely many. -/
theorem minimal_bad [IsTrans α r] (m : α → ℕ) (h : ¬Good r S) :
    ∃ f, Bad r S f ∧ Good r {x | x ∈ S ∧ ∃ i, r x (f i) ∧ m x < m (f i)} := by
  classical
  obtain ⟨f,bf,lo⟩ := minimal m h
  refine ⟨f,bf,?_⟩
  by_contra no
  obtain ⟨g,bg⟩ := bad_of_not_good no
  choose host rel small using (fun i => (bg.1 i).2)
  obtain ⟨k,_,least⟩ := (measure host).wf.has_min Set.univ Set.univ_nonempty
  have le (i : ℕ) : host k ≤ host i := le_of_not_gt (least i (Set.mem_univ _))
  let y (i : ℕ) := if i < host k then f i else g (k + (i-host k))
  have by' : Bad r S y := by
    constructor
    · intro i
      unfold y
      split
      · exact bf.1 _
      · exact (bg.1 _).1
    intro i j ij
    unfold y
    split <;> split
    · exact bf.2 _ _ ij
    · exact fun a => bf.2 i _ (lt_of_lt_of_le (by assumption) (le _)) (trans_of r a (rel _))
    · omega
    · exact bg.2 _ _ (by omega)
  have impossible := lo (host k) y by' (by intro i hi; simp [y,hi])
  exact (small k).not_ge (by simpa [y] using impossible)

#print axioms minimal_bad
end KiwiLean.P25b
