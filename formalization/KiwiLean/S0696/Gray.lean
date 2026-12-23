module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Induction
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace KiwiLean.S0696

variable {α : Type*}

def AdjSwap (l l' : List α) : Prop :=
  ∃ (pre post : List α) (x y : α), l = pre ++ x :: y :: post ∧ l' = pre ++ y :: x :: post

inductive AdjChain (R : α → α → Prop) : List α → Prop where
  | nil : AdjChain R []
  | singleton (a : α) : AdjChain R [a]
  | cons {a b : α} {l : List α} : R a b → AdjChain R (b :: l) → AdjChain R (a :: b :: l)

def LastRel (R : α → α → Prop) : List α → α → Prop
  | [], _ => True
  | [a], x => R a x
  | _ :: b :: l, x => LastRel R (b :: l) x

lemma adjSwap_symm {l l' : List α} (h : AdjSwap l l') : AdjSwap l' l := by
  obtain ⟨pre, post, x, y, rfl, rfl⟩ := h
  exact ⟨pre, post, y, x, rfl, rfl⟩

lemma adjChain_of_getElem {R : α → α → Prop} {l : List α}
    (h : ∀ i (hi : i + 1 < l.length), R l[i] l[i + 1]) : AdjChain R l := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton a
    | cons b l =>
      apply AdjChain.cons (by simpa using h 0 (by simp))
      apply ih
      intro i hi
      have h' := h (i + 1) (by simp at hi ⊢; omega)
      simpa using h'

lemma adjChain_getElem {R : α → α → Prop} {l : List α} (h : AdjChain R l)
    (i : ℕ) (hi : i + 1 < l.length) : R l[i] l[i + 1] := by
  induction h generalizing i with
  | nil => simp at hi
  | singleton a => simp at hi
  | @cons a b l hab hchain ih =>
    cases i with
    | zero => exact hab
    | succ i =>
      have hi' : i + 1 < (b :: l).length := by simp at hi ⊢; omega
      have h' := ih i hi'
      simpa using h'

lemma adjChain_reverse {R : α → α → Prop} (hsymm : ∀ a b, R a b → R b a)
    {l : List α} (h : AdjChain R l) : AdjChain R l.reverse := by
  apply adjChain_of_getElem
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  let k := l.length - 1 - (i + 1)
  have hk : k + 1 < l.length := by dsimp [k]; omega
  have hrel := adjChain_getElem h k hk
  have e₁ : l.length - 1 - i = k + 1 := by dsimp [k]; omega
  have e₂ : l.length - 1 - (i + 1) = k := rfl
  simp only [e₁, e₂]
  exact hsymm _ _ hrel

lemma lastRel_snoc (R : α → α → Prop) (l : List α) (x y : α) :
    LastRel R (l ++ [x]) y = R x y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact ih

lemma lastRel_of_getLast?_eq {R : α → α → Prop} {l : List α} {x y : α}
    (hl : l.getLast? = some x) (h : R x y) : LastRel R l y := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  rw [lastRel_snoc]
  exact h

lemma adjChain_append_cons {R : α → α → Prop} {l : List α} {x : α} {ls : List α}
    (h : AdjChain R l) (hs : AdjChain R (x :: ls)) (hx : LastRel R l x) :
    AdjChain R (l ++ x :: ls) := by
  induction l with
  | nil => exact hs
  | cons a l ih =>
    cases l with
    | nil => exact .cons hx hs
    | cons b l =>
      cases h with
      | cons hab htail => exact .cons hab (ih htail hx)

lemma adjChain_append_of_head? {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : AdjChain R l₁) (h₂ : AdjChain R l₂)
    (h : ∃ x, LastRel R l₁ x ∧ l₂.head? = some x) : AdjChain R (l₁ ++ l₂) := by
  cases l₂ with
  | nil => simpa using h₁
  | cons x ls =>
    obtain ⟨y, hy, head⟩ := h
    simp only [List.head?_cons, Option.some.injEq] at head
    subst y
    exact adjChain_append_cons h₁ h₂ hy

lemma insertIdx_eq_take_drop (l : List α) (i : ℕ) (x : α) (h : i ≤ l.length) :
    l.insertIdx i x = l.take i ++ x :: l.drop i := by
  induction l generalizing i with
  | nil =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    subst i
    rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons]
      exact congrArg (fun z ↦ a :: z) (ih i (by simpa using h))

lemma adjSwap_insertIdx_succ (l : List α) (x : α) (i : ℕ) (h : i < l.length) :
    AdjSwap (l.insertIdx i x) (l.insertIdx (i + 1) x) := by
  refine ⟨l.take i, l.drop (i + 1), x, l[i], ?_, ?_⟩
  · rw [insertIdx_eq_take_drop l i x h.le, List.drop_eq_getElem_cons h]
  · rw [insertIdx_eq_take_drop l (i + 1) x (Nat.succ_le_of_lt h), List.take_add_one,
      List.getElem?_eq_getElem h]
    simp only [Option.toList_some, List.singleton_append, List.append_assoc]

lemma adjChain_permutationsAux (x : α) (l : List α) :
    AdjChain AdjSwap (List.permutations'Aux x l) := by
  apply adjChain_of_getElem
  intro i hi
  have hi0 : i < (List.permutations'Aux x l).length := by
    rw [List.length_permutations'Aux] at hi ⊢
    omega
  rw [List.getElem_permutations'Aux l x i hi0,
    List.getElem_permutations'Aux l x (i + 1) hi]
  apply adjSwap_insertIdx_succ
  rw [List.length_permutations'Aux] at hi
  omega

lemma head_permutationsAux (x : α) (l : List α) :
    (List.permutations'Aux x l).head? = some (x :: l) := by
  cases l <;> rfl

lemma getLast_permutationsAux (x : α) (l : List α) :
    (List.permutations'Aux x l).getLast? = some (l ++ [x]) := by
  rw [List.getLast?_eq_getElem?, List.length_permutations'Aux]
  simp only [Nat.add_sub_cancel]
  rw [List.getElem?_eq_getElem (by rw [List.length_permutations'Aux]; omega)]
  rw [List.getElem_permutations'Aux]
  rw [insertIdx_eq_take_drop l l.length x le_rfl]
  simp

lemma permutationsAux_ne_nil (x : α) (l : List α) : List.permutations'Aux x l ≠ [] := by
  intro h
  have hlen := List.length_permutations'Aux l x
  rw [h] at hlen
  simp at hlen

def orientedBlock (x : α) (reverse : Bool) (l : List α) : List (List α) :=
  if reverse then (List.permutations'Aux x l).reverse else List.permutations'Aux x l

def grayStep (x : α) (reverse : Bool) : List (List α) → List (List α)
  | [] => []
  | l :: ls => orientedBlock x reverse l ++ grayStep x (!reverse) ls

def gray : List α → List (List α)
  | [] => [[]]
  | x :: l => grayStep x true (gray l)

lemma grayStep_perm (x : α) (reverse : Bool) (blocks : List (List α)) :
    (grayStep x reverse blocks).Perm (blocks.flatMap (List.permutations'Aux x)) := by
  induction blocks generalizing reverse with
  | nil => rfl
  | cons a blocks ih =>
    rw [grayStep, List.flatMap_cons]
    cases reverse with
    | false => exact (List.Perm.refl _).append (ih true)
    | true => exact (List.reverse_perm _).append (ih false)

lemma gray_perm_permutations' (l : List α) : (gray l).Perm l.permutations' := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [gray, List.permutations']
    exact (grayStep_perm x true (gray l)).trans (ih.flatMap_right _)

lemma mem_gray_iff {l t : List α} : t ∈ gray l ↔ t.Perm l := by
  exact (gray_perm_permutations' l).mem_iff.trans List.mem_permutations'

lemma nodup_gray {l : List α} (hl : l.Nodup) : (gray l).Nodup := by
  have hp : l.permutations'.Nodup :=
    (List.permutations_perm_permutations' l).nodup_iff.mp (List.nodup_permutations l hl)
  exact (gray_perm_permutations' l).nodup_iff.mpr hp

lemma length_gray (l : List α) : (gray l).length = l.length.factorial := by
  exact (gray_perm_permutations' l).length_eq.trans
    ((List.permutations_perm_permutations' l).length_eq.symm.trans (List.length_permutations l))

lemma orientedBlock_ne_nil (x : α) (reverse : Bool) (l : List α) :
    orientedBlock x reverse l ≠ [] := by
  cases reverse <;> simp [orientedBlock, permutationsAux_ne_nil]

lemma head_orientedBlock (x : α) (reverse : Bool) (l : List α) :
    (orientedBlock x reverse l).head? =
      if reverse then some (l ++ [x]) else some (x :: l) := by
  cases reverse <;>
    simp [orientedBlock, List.head?_reverse, head_permutationsAux, getLast_permutationsAux]

lemma getLast_orientedBlock (x : α) (reverse : Bool) (l : List α) :
    (orientedBlock x reverse l).getLast? =
      if reverse then some (x :: l) else some (l ++ [x]) := by
  cases reverse <;>
    simp [orientedBlock, List.getLast?_reverse, head_permutationsAux, getLast_permutationsAux]

lemma adjChain_orientedBlock (x : α) (reverse : Bool) (l : List α) :
    AdjChain AdjSwap (orientedBlock x reverse l) := by
  cases reverse with
  | false => exact adjChain_permutationsAux x l
  | true => exact adjChain_reverse (fun _ _ h ↦ adjSwap_symm h) (adjChain_permutationsAux x l)

lemma head_grayStep (x : α) (reverse : Bool) (a : List α) (l : List (List α)) :
    (grayStep x reverse (a :: l)).head? =
      if reverse then some (a ++ [x]) else some (x :: a) := by
  rw [grayStep, List.head?_append_of_ne_nil _ (orientedBlock_ne_nil x reverse a)]
  exact head_orientedBlock x reverse a

lemma adjSwap_cons (x : α) {a b : List α} (h : AdjSwap a b) : AdjSwap (x :: a) (x :: b) := by
  obtain ⟨pre, post, u, v, rfl, rfl⟩ := h
  exact ⟨x :: pre, post, u, v, rfl, rfl⟩

lemma adjSwap_concat (x : α) {a b : List α} (h : AdjSwap a b) :
    AdjSwap (a ++ [x]) (b ++ [x]) := by
  obtain ⟨pre, post, u, v, rfl, rfl⟩ := h
  refine ⟨pre, post ++ [x], u, v, ?_, ?_⟩ <;> simp [List.append_assoc]

lemma adjChain_grayStep (x : α) (reverse : Bool) {l : List (List α)}
    (h : AdjChain AdjSwap l) : AdjChain AdjSwap (grayStep x reverse l) := by
  induction h generalizing reverse with
  | nil => exact .nil
  | singleton a => simpa [grayStep] using adjChain_orientedBlock x reverse a
  | @cons a b l hab hchain ih =>
    rw [grayStep]
    apply adjChain_append_of_head? (adjChain_orientedBlock x reverse a) (ih (!reverse))
    cases reverse with
    | false =>
      refine ⟨b ++ [x], ?_, ?_⟩
      · apply lastRel_of_getLast?_eq (getLast_orientedBlock x false a)
        exact adjSwap_concat x hab
      · simpa using head_grayStep x true b l
    | true =>
      refine ⟨x :: b, ?_, ?_⟩
      · apply lastRel_of_getLast?_eq (getLast_orientedBlock x true a)
        exact adjSwap_cons x hab
      · simpa using head_grayStep x false b l

lemma adjChain_gray (l : List α) : AdjChain AdjSwap (gray l) := by
  induction l with
  | nil => simpa [gray] using (AdjChain.singleton (R := AdjSwap) ([] : List α))
  | cons x l ih =>
    rw [gray]
    exact adjChain_grayStep x true ih

lemma grayStep_ne_nil (x : α) (reverse : Bool) (blocks : List (List α))
    (h : blocks ≠ []) : grayStep x reverse blocks ≠ [] := by
  cases blocks with
  | nil => exact (h rfl).elim
  | cons a blocks =>
    intro hnil
    rw [grayStep] at hnil
    exact orientedBlock_ne_nil x reverse a (List.append_eq_nil_iff.mp hnil).1

lemma getLast_grayStep_cons_of_ne_nil (x : α) (reverse : Bool) (a : List α)
    (blocks : List (List α)) (h : blocks ≠ []) :
    (grayStep x reverse (a :: blocks)).getLast? = (grayStep x (!reverse) blocks).getLast? := by
  rw [grayStep, List.getLast?_append]
  have hne := grayStep_ne_nil x (!reverse) blocks h
  have hlast : (grayStep x (!reverse) blocks).getLast? ≠ none := by
    rw [Ne, List.getLast?_eq_none_iff]
    exact hne
  cases h' : (grayStep x (!reverse) blocks).getLast? with
  | none => exact (hlast h').elim
  | some v => rfl

lemma getLast_grayStep_true_of_two_dvd (x : α) (blocks : List (List α))
    (he : 2 ∣ blocks.length) (hne : blocks ≠ []) :
    (grayStep x true blocks).getLast? = blocks.getLast?.map (fun a ↦ a ++ [x]) := by
  induction blocks using List.twoStepInduction with
  | nil => exact (hne rfl).elim
  | singleton a =>
    obtain ⟨k, hk⟩ := he
    simp at hk
    omega
  | cons_cons a b blocks ih _ =>
    have hblocks : 2 ∣ blocks.length := by
      obtain ⟨k, hk⟩ := he
      refine ⟨k - 1, ?_⟩
      simp only [List.length_cons] at hk ⊢
      omega
    by_cases hr : blocks = []
    · subst blocks
      simp [grayStep, orientedBlock, List.getLast?_append]
      exact Or.inl (getLast_permutationsAux x b)
    · have hlast := ih hblocks hr
      rw [getLast_grayStep_cons_of_ne_nil x true a (b :: blocks) (by simp)]
      simp only [Bool.not_true]
      rw [getLast_grayStep_cons_of_ne_nil x false b blocks hr]
      simp only [Bool.not_false]
      rw [hlast]
      rw [List.getLast?_cons_of_ne_nil (x := a) (by simp),
        List.getLast?_cons_of_ne_nil (x := b) hr]

def CyclicAdjSwap (l : List (List α)) : Prop :=
  ∃ a b, l.getLast? = some a ∧ l.head? = some b ∧ AdjSwap a b

lemma gray_ne_nil (l : List α) : gray l ≠ [] := by
  intro h
  have hlen := length_gray l
  rw [h] at hlen
  simp only [List.length_nil] at hlen
  have hp := Nat.factorial_pos l.length
  omega

lemma head_gray_cons (x : α) (l : List α) :
    (gray (x :: l)).head? = (gray l).head?.map (fun a ↦ a ++ [x]) := by
  change (grayStep x true (gray l)).head? = (gray l).head?.map (fun a ↦ a ++ [x])
  cases h : gray l with
  | nil => simp [grayStep]
  | cons a blocks =>
    rw [head_grayStep]
    simp

lemma getLast_gray_cons_of_two_dvd (x : α) (l : List α)
    (he : 2 ∣ (gray l).length) :
    (gray (x :: l)).getLast? = (gray l).getLast?.map (fun a ↦ a ++ [x]) := by
  change (grayStep x true (gray l)).getLast? = (gray l).getLast?.map (fun a ↦ a ++ [x])
  rw [getLast_grayStep_true_of_two_dvd x (gray l) he (gray_ne_nil l)]

lemma cyclicAdjSwap_gray (l : List α) (hl : 2 ≤ l.length) : CyclicAdjSwap (gray l) := by
  induction l using List.twoStepInduction with
  | nil => simp at hl
  | singleton a => simp at hl
  | cons_cons x y l _ ih =>
    by_cases hr : l = []
    · subst l
      exact ⟨[x, y], [y, x], rfl, rfl, ⟨[], [], x, y, rfl, rfl⟩⟩
    · have hlen : 2 ≤ (y :: l).length := by
        have hp : 0 < l.length := List.length_pos_iff.mpr hr
        simp only [List.length_cons]
        omega
      obtain ⟨a, b, ha, hb, hab⟩ := ih y hlen
      have hfac : 2 ∣ (gray (y :: l)).length := by
        rw [length_gray]
        have hd := Nat.factorial_dvd_factorial (m := 2) (n := (y :: l).length) (by omega)
        simpa using hd
      refine ⟨a ++ [x], b ++ [x], ?_, ?_, adjSwap_concat x hab⟩
      · rw [getLast_gray_cons_of_two_dvd x (y :: l) hfac, ha]
        rfl
      · rw [head_gray_cons, hb]
        rfl

lemma head_gray_of_ne_nil (l : List α) (hl : l ≠ []) : (gray l).head? = some l.reverse := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      rw [head_gray_cons, ih (by simp)]
      simp [List.reverse_cons, List.append_assoc]

lemma insertIdx_pre_zero (z : α) (pre : List α) (x y : α) :
    (pre ++ x :: y :: []).insertIdx pre.length z = pre ++ z :: x :: y :: [] := by
  rw [insertIdx_eq_take_drop _ _ _ (by simp)]
  simp

lemma insertIdx_pre_one (z : α) (pre : List α) (x y : α) :
    (pre ++ x :: y :: []).insertIdx (pre.length + 1) z = pre ++ x :: z :: y :: [] := by
  rw [insertIdx_eq_take_drop _ _ _ (by simp)]
  simp [List.take_append, List.drop_append, List.append_assoc]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
  simp

lemma insertIdx_pre_two (z : α) (pre : List α) (x y : α) :
    (pre ++ x :: y :: []).insertIdx (pre.length + 2) z = pre ++ x :: y :: z :: [] := by
  rw [insertIdx_eq_take_drop _ _ _ (by simp)]
  simp [List.take_append, List.drop_append, List.append_assoc]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]

lemma drop_permutationsAux_last_three (z : α) (pre : List α) (x y : α) :
    (List.permutations'Aux z (pre ++ x :: y :: [])).drop pre.length =
      [pre ++ z :: x :: y :: [], pre ++ x :: z :: y :: [], pre ++ x :: y :: z :: []] := by
  apply List.ext_getElem
  · rw [List.length_drop, List.length_permutations'Aux]
    simp
    omega
  · intro i hi hi'
    rw [List.getElem_drop, List.getElem_permutations'Aux]
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi'; omega
    rcases hi3 with rfl | rfl | rfl
    · simpa using insertIdx_pre_zero z pre x y
    · simpa using insertIdx_pre_one z pre x y
    · simpa using insertIdx_pre_two z pre x y

lemma take_three_reverse_permutationsAux (z : α) (pre : List α) (x y : α) :
    (List.permutations'Aux z (pre ++ x :: y :: [])).reverse.take 3 =
      [pre ++ x :: y :: z :: [], pre ++ x :: z :: y :: [], pre ++ z :: x :: y :: []] := by
  rw [List.take_reverse]
  have hlen : (List.permutations'Aux z (pre ++ x :: y :: [])).length - 3 = pre.length := by
    rw [List.length_permutations'Aux]
    simp
  rw [hlen, drop_permutationsAux_last_three]
  simp

lemma take_three_grayStep (z : α) (pre : List α) (x y : α) (blocks : List (List α)) :
    (grayStep z true ((pre ++ x :: y :: []) :: blocks)).take 3 =
      [pre ++ x :: y :: z :: [], pre ++ x :: z :: y :: [], pre ++ z :: x :: y :: []] := by
  rw [grayStep]
  change ((List.permutations'Aux z (pre ++ x :: y :: [])).reverse ++
    grayStep z false blocks).take 3 = _
  rw [List.take_append_of_le_length (by
    rw [List.length_reverse, List.length_permutations'Aux]
    simp)]
  exact take_three_reverse_permutationsAux z pre x y

lemma take_three_gray_cons (z y x : α) (pre : List α) :
    (gray (z :: y :: x :: pre)).take 3 =
      [pre.reverse ++ x :: y :: z :: [], pre.reverse ++ x :: z :: y :: [],
        pre.reverse ++ z :: x :: y :: []] := by
  have hh := head_gray_of_ne_nil (y :: x :: pre) (by simp)
  obtain ⟨blocks, hblocks⟩ := List.head?_eq_some_iff.mp hh
  rw [gray, hblocks]
  simpa [List.reverse_cons, List.append_assoc] using take_three_grayStep z pre.reverse x y blocks

end KiwiLean.S0696
