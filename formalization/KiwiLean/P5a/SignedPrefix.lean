module

public import KiwiLean.P5a.SignedContour

/-!
# Decoding a fixed number of signed excursions

The return step following a list of children marks the end of the list,
so no extra information about its length is needed. At each root the
first step determines whether the excursion must be reflected.
-/

@[expose] public section

namespace KiwiLean.P5a.Forest

/-- Two unsigned forests followed by a descending step have the same parse
if one stream extends the other. Their remaining inputs are still comparable. -/
theorem contour_delimited_prefix {f g : List Tree} {x y : List ℝ}
    (hp : contour f ++ (-1) :: x <+: contour g ++ (-1) :: y) :
    f = g ∧ x <+: y := by
  induction f using contour.induct generalizing g x y with
  | case1 =>
    rcases g with _ | ⟨⟨ds⟩, ts⟩
    · simpa [contour] using hp
    · norm_num [contour] at hp
  | case2 cs ts hc ht =>
    rcases g with _ | ⟨⟨ds⟩, us⟩
    · norm_num [contour] at hp
    · simp only [contour, List.cons_append, List.append_assoc, List.cons_prefix_cons] at hp
      obtain ⟨rfl, htail⟩ := hc hp.2
      obtain ⟨rfl, hrest⟩ := ht htail
      exact ⟨rfl, hrest⟩

theorem contour_single_prefix {u v : Tree} {x y : List ℝ}
    (hp : contour [u] ++ x <+: contour [v] ++ y) : u = v ∧ x <+: y := by
  obtain ⟨cs⟩ := u
  obtain ⟨ds⟩ := v
  simp only [contour, List.cons_append, List.append_assoc, List.nil_append,
    List.cons_prefix_cons] at hp
  obtain ⟨rfl, hrest⟩ := contour_delimited_prefix hp.2
  exact ⟨rfl, hrest⟩

private theorem signed_head {u v : Tree} {b c : Bool} {x y : List ℝ}
    (hp : (if b then contour [u] else (contour [u]).map Neg.neg) ++ x <+:
      (if c then contour [v] else (contour [v]).map Neg.neg) ++ y) :
    u = v ∧ b = c ∧ x <+: y := by
  cases b <;> cases c
  · have he := hp.map Neg.neg
    simp [List.map_map] at he
    have huv := (contour_single_prefix he).1
    subst v
    exact ⟨rfl, rfl, (List.prefix_append_right_inj _).mp hp⟩
  · cases u
    cases v
    norm_num [contour] at hp
  · cases u
    cases v
    norm_num [contour] at hp
  · have he := contour_single_prefix hp
    exact ⟨he.1, rfl, he.2⟩

/-- At a fixed number of roots the signed contour words form a prefix code. -/
theorem signedContour_prefix {f g : List Tree} {s t : List Bool}
    (hfg : f.length = g.length) (hs : s.length = f.length) (ht : t.length = g.length)
    (hp : signedContour f s <+: signedContour g t) : f = g ∧ s = t := by
  induction f generalizing g s t with
  | nil =>
    cases g <;> cases s <;> cases t <;> simp_all
  | cons u us ih =>
    cases g with
    | nil => simp at hfg
    | cons v vs =>
      cases s with
      | nil => simp at hs
      | cons b bs =>
        cases t with
        | nil => simp at ht
        | cons c cs =>
          rw [signedContour, signedContour] at hp
          obtain ⟨rfl, rfl, htail⟩ := signed_head hp
          obtain ⟨rfl, rfl⟩ := ih (Nat.succ.inj hfg) (Nat.succ.inj hs) (Nat.succ.inj ht) htail
          exact ⟨rfl, rfl⟩

/-- The equal-word specialization is useful when summing over finite sign lists. -/
theorem signedContour_injective {f g : List Tree} {s t : List Bool}
    (hfg : f.length = g.length) (hs : s.length = f.length) (ht : t.length = g.length)
    (he : signedContour f s = signedContour g t) : f = g ∧ s = t :=
  signedContour_prefix hfg hs ht (by rw [he])

private theorem path_prefix {m n : ℕ} (x : ℕ → ℝ) (hmn : m ≤ n) :
    (List.range m).map x <+: (List.range n).map x := by
  apply List.IsPrefix.map
  rw [List.range_eq_range', List.range_eq_range', ← Nat.add_sub_of_le hmn,
    ← List.range'_append_1]
  exact List.prefix_append _ _

/-- A single increment sequence cannot start with two distinct signed
forests having the same number of roots. -/
theorem signedContour_same_path {f g : List Tree} {s t : List Bool} {x : ℕ → ℝ}
    (hfg : f.length = g.length) (hs : s.length = f.length) (ht : t.length = g.length)
    (hf : (List.range (signedContour f s).length).map x = signedContour f s)
    (hg : (List.range (signedContour g t).length).map x = signedContour g t) :
    f = g ∧ s = t := by
  rcases le_total (signedContour f s).length (signedContour g t).length with h | h
  · have hp := path_prefix x h
    rw [hf, hg] at hp
    exact signedContour_prefix hfg hs ht hp
  · have hp := path_prefix x h
    rw [hg, hf] at hp
    obtain ⟨h₁, h₂⟩ := signedContour_prefix hfg.symm ht hs hp
    exact ⟨h₁.symm, h₂.symm⟩

end KiwiLean.P5a.Forest
