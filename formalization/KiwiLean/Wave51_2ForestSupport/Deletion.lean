import KiwiLean.Wave51_2ForestSupport.ForestWords

namespace KiwiLean.Wave51_2

/-- A mask marks the prescribed component positions (true = forced singleton). -/
inductive DeleteMarked : List Bool → List (List ℤ) → List (List ℤ) → Prop
  | nil : DeleteMarked [] [] []
  | marked {p f r} : DeleteMarked p f r → DeleteMarked (true::p) ([-1]::f) r
  | free {p f r} (v : List ℤ) : DeleteMarked p f r → DeleteMarked (false::p) (v::f) (v::r)

theorem marked_lengths {p : List Bool} {f r : List (List ℤ)} (h : DeleteMarked p f r) :
    f.length = p.length ∧ r.length + p.count true = p.length := by
  induction h with
  | nil => simp
  | marked _ ih =>
    simp [ih.1, ← Nat.add_assoc, ih.2]
  | free _ _ ih =>
    simp [ih.1]
    omega

theorem marked_histogram {p : List Bool} {f r : List (List ℤ)} (h : DeleteMarked p f r) :
    f.flatten.Perm (List.replicate (p.count true) (-1) ++ r.flatten) := by
  induction h with
  | nil => simp
  | marked _ ih =>
    simpa [List.replicate_succ] using List.Perm.cons (-1) ih
  | @free p f r v h ih =>
    have h' := ih.append_left v
    apply h'.trans
    simp
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := v) (l₂ := List.replicate (p.count true) (-1))).append_right r.flatten

theorem marked_exists {p : List Bool} {r : List (List ℤ)}
    (hr : r.length + p.count true = p.length) :
    ∃ f, DeleteMarked p f r := by
  induction p generalizing r with
  | nil =>
    have hz : r.length = 0 := by simpa using hr
    rw [List.length_eq_zero_iff.mp hz]
    exact ⟨[], .nil⟩
  | cons h p ih =>
    cases h with
    | true =>
      have he : r.length + p.count true = p.length := by
        simpa [← Nat.add_assoc] using hr
      obtain ⟨f,h⟩ := ih he
      exact ⟨[-1]::f, .marked h⟩
    | false =>
      cases r with
      | nil =>
        have hb := List.count_le_length (a := true) (l := p)
        simp at hr
        omega
      | cons v r =>
        have he : r.length + p.count true = p.length := by
          simp at hr
          omega
        obtain ⟨f,h⟩ := ih he
        exact ⟨v::f, .free v h⟩

theorem marked_insert_unique {p : List Bool} {f g r : List (List ℤ)}
    (hf : DeleteMarked p f r) (hg : DeleteMarked p g r) : f = g := by
  induction hf generalizing g with
  | nil => cases hg; rfl
  | marked _ ih =>
    cases hg with
    | marked hg => rw [ih hg]
  | free _ _ ih =>
    cases hg with
    | free _ hg => rw [ih hg]

theorem marked_delete_unique {p : List Bool} {f r s : List (List ℤ)}
    (hr : DeleteMarked p f r) (hs : DeleteMarked p f s) : r = s := by
  induction hr generalizing s with
  | nil => cases hs; rfl
  | marked _ ih =>
    cases hs with
    | marked hg => exact ih hg
  | free _ _ ih =>
    cases hs with
    | free _ hg => rw [ih hg]

theorem singleton_block : TreeBlock [-1] := by
  constructor
  · intro a ha
    have he : a = -1 := by simpa using ha
    omega
  · constructor
    · simp
    · intro k hk
      have : k = 0 := by simp at hk; exact hk
      simp [this]

theorem marked_preserves_tree {p : List Bool} {f r : List (List ℤ)} (h : DeleteMarked p f r) :
    (∀ v ∈ f, TreeBlock v) ↔ (∀ v ∈ r, TreeBlock v) := by
  induction h with
  | nil => simp
  | marked _ ih => simp [ih,singleton_block]
  | free _ _ ih => simp [ih]

def BlockClass (m : ℕ) (hist : List ℤ) :=
  {v : List (List ℤ) // v.length = m ∧ (∀ b ∈ v, TreeBlock b) ∧ v.flatten.Perm hist}

def ForcedClass (p : List Bool) (hist : List ℤ) :=
  {v : BlockClass p.length hist // ∃ r, DeleteMarked p v.val r}

theorem flatten_perm_of_marked {p : List Bool} {v r : List (List ℤ)} {hist : List ℤ}
    (h : DeleteMarked p v r)
    (hv : v.flatten.Perm (List.replicate (p.count true) (-1) ++ hist)) :
    r.flatten.Perm hist :=
  (List.perm_append_left_iff _).1 ((marked_histogram h).symm.trans hv)

noncomputable def insertMarked (p : List Bool) (hist : List ℤ)
    (v : BlockClass (p.length - p.count true) hist) :
    ForcedClass p (List.replicate (p.count true) (-1) ++ hist) := by
  let rest := v.val
  have hlen : rest.length + p.count true = p.length := by
    have hc := List.count_le_length (a := true) (l := p)
    have h := v.property.1
    change rest.length = _ at h
    omega
  let f := Classical.choose (marked_exists hlen)
  have hf : DeleteMarked p f rest := Classical.choose_spec (marked_exists hlen)
  exact ⟨⟨f, (marked_lengths hf).1, (marked_preserves_tree hf).2 v.property.2.1,
      (marked_histogram hf).trans (v.property.2.2.append_left _)⟩, ⟨rest,hf⟩⟩

theorem insertMarked_relation (p : List Bool) (hist : List ℤ)
    (v : BlockClass (p.length - p.count true) hist) :
    DeleteMarked p (insertMarked p hist v).val.val v.val := by
  have hlen : v.val.length + p.count true = p.length := by
    have hc := List.count_le_length (a := true) (l := p)
    have h := v.property.1
    omega
  change DeleteMarked p (Classical.choose (marked_exists hlen)) v.val
  exact Classical.choose_spec (marked_exists hlen)

noncomputable def markedEquiv (p : List Bool) (hist : List ℤ) :
    BlockClass (p.length - p.count true) hist ≃
      ForcedClass p (List.replicate (p.count true) (-1) ++ hist) := by
  apply Equiv.ofBijective (insertMarked p hist)
  constructor
  · intro f g h
    apply Subtype.ext
    have hval := congrArg (fun z : ForcedClass p _ => z.val.val) h
    exact marked_delete_unique (insertMarked_relation p hist f)
      (hval ▸ insertMarked_relation p hist g)
  · intro v
    obtain ⟨r, hr⟩ := v.property
    have hlen : r.length = p.length - p.count true := by
      have hh := (marked_lengths hr).2
      omega
    let x : BlockClass (p.length - p.count true) hist :=
      ⟨r,hlen,(marked_preserves_tree hr).1 v.val.property.2.1,
        flatten_perm_of_marked hr v.val.property.2.2⟩
    refine ⟨x, Subtype.ext (Subtype.ext ?_)⟩
    exact marked_insert_unique (insertMarked_relation p hist x) hr

theorem prescribed_singleton_count (p : List Bool) (hist : List ℤ) :
    Nat.card (ForcedClass p (List.replicate (p.count true) (-1) ++ hist)) =
    Nat.card (BlockClass (p.length - p.count true) hist) :=
  Nat.card_congr (markedEquiv p hist).symm

end KiwiLean.Wave51_2
