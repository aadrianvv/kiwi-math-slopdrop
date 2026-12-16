import KiwiLean.R404.TriangularPatchFamilySpacing

/-! Literal finite §8 shield geometry: locations of all open and
closed crossing windows, separation between colors, and O(k) many
requirements. This file does not use a planar crossing theorem. -/

noncomputable section

open Set Finset
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

abbrev ShieldOpenIndex := Fin 2 × ℤ
abbrev ShieldClosedIndex := Fin 6 × ℤ

def shieldWindow (l : ℕ) (a b c d : ℤ) : Set Site :=
  {z | a*(l:ℤ) ≤ z.1 ∧ z.1 ≤ b*(l:ℤ) ∧ c*(l:ℤ) ≤ z.2 ∧ z.2 ≤ d*(l:ℤ)}

private theorem shieldWindow_mono (l : ℕ) {a b c d a' b' c' d' : ℤ}
    (ha : a' ≤ a) (hb : b ≤ b') (hc : c' ≤ c) (hd : d ≤ d') :
    shieldWindow l a b c d ⊆ shieldWindow l a' b' c' d' := by
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  have H : 0 ≤ (l:ℤ) := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right ha H).trans h₁,h₂.trans (mul_le_mul_of_nonneg_right hb H),
    (mul_le_mul_of_nonneg_right hc H).trans h₃,h₄.trans (mul_le_mul_of_nonneg_right hd H)⟩

def shieldOpenIndices (k : ℕ) : Finset ShieldOpenIndex :=
  ({0} ×ˢ Finset.Icc 1 (k:ℤ)) ∪ ({1} ×ˢ Finset.Icc 1 ((k:ℤ)-1))

def shieldClosedIndices (k : ℕ) : Finset ShieldClosedIndex :=
  (({0,1} ×ˢ Finset.Icc 0 (4*(k:ℤ)+4)) ∪ ({2,3} ×ˢ Finset.Icc 0 (4*(k:ℤ)+3))) ∪ {(4,0),(5,0)}

def shieldRootWindow (l : ℕ) : Set Site := shieldWindow l (-2) 10 (-2) 2

def shieldCentralWindow (k l : ℕ) : Set Site := shieldWindow l (-2) (8*(k:ℤ)+2) (-2) 2

/-- Circuit window i is a box of radius l. Joining i to i+1 uses the
whole interval of the two centers enlarged by 2l in both directions. -/
def shieldOpenWindow (l : ℕ) (i : ShieldOpenIndex) : Set Site :=
  if i.1 = 0 then shieldWindow l (8*i.2-1) (8*i.2+1) (-1) 1
  else shieldWindow l (8*i.2-2) (8*i.2+10) (-2) 2

def shieldOpenPosition : ShieldOpenIndex ↪ Fin 2 × ℤ where
  toFun i := (i.1,8*i.2)
  inj' := by
    intro i j h
    apply Prod.ext
    · have H := congrArg (fun p : Fin 2 × ℤ => p.1) h
      exact H
    · have H := congrArg Prod.snd h
      change 8*i.2 = 8*j.2 at H
      omega

/-- Top and bottom long crossings have width 4l and stride 2l;
the connectors in their overlaps have width 2l, as do the end caps. -/
def shieldClosedCenter (k : ℕ) (i : ShieldClosedIndex) : ℤ :=
  if i.1.val < 2 then 2*i.2-4 else if i.1.val < 4 then 2*i.2-3
    else if i.1 = 4 then i.2-5 else i.2+8*(k:ℤ)+5

def shieldClosedHalfWidth (i : ShieldClosedIndex) : ℤ := if i.1.val < 2 then 2 else 1

def shieldClosedWindow (k l : ℕ) (i : ShieldClosedIndex) : Set Site :=
  let c := shieldClosedCenter k i
  let w := shieldClosedHalfWidth i
  if i.1.val < 4 then
    if i.1 = 0 ∨ i.1 = 2 then shieldWindow l (c-w) (c+w) 4 6
    else shieldWindow l (c-w) (c+w) (-6) (-4)
  else shieldWindow l (c-w) (c+w) (-6) 6

def shieldClosedPosition (k : ℕ) : ShieldClosedIndex ↪ Fin 6 × ℤ where
  toFun i := (i.1,shieldClosedCenter k i)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have H := congrArg Prod.fst h
    change i = j at H
    subst j
    have H' := congrArg Prod.snd h
    change shieldClosedCenter k (i,x) = shieldClosedCenter k (i,y) at H'
    suffices x = y by simp [this]
    unfold shieldClosedCenter at H'
    dsimp only at H'
    split_ifs at H' <;> omega

theorem shieldRootWindow_subset_central {k l : ℕ} (hk : 0 < k) :
    shieldRootWindow l ⊆ shieldCentralWindow k l :=
  shieldWindow_mono _ le_rfl (by omega) le_rfl le_rfl

theorem shieldOpenWindow_subset_central {k l : ℕ} {i : ShieldOpenIndex}
    (hi : i ∈ shieldOpenIndices k) : shieldOpenWindow l i ⊆ shieldCentralWindow k l := by
  rcases Finset.mem_union.mp hi with h | h
  · obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    have he := Finset.mem_singleton.mp h₁
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp h₂
    rw [shieldOpenWindow,ite_eq_left he]
    exact shieldWindow_mono _ (by omega) (by omega) (by norm_num) (by norm_num)
  · obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    have he := Finset.mem_singleton.mp h₁
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp h₂
    have hn : i.1 ≠ 0 := by rw [he]; decide
    rw [shieldOpenWindow,ite_eq_right hn]
    exact shieldWindow_mono _ (by omega) (by omega) le_rfl le_rfl

theorem shieldClosedWindow_disjoint_central {k l : ℕ} {i : ShieldClosedIndex}
    (hl : 0 < l) (hi : i ∈ shieldClosedIndices k) :
    Disjoint (shieldCentralWindow k l) (shieldClosedWindow k l i) := by
  apply Set.disjoint_left.mpr
  intro z hz h
  have H : 0 < (l:ℤ) := by exact_mod_cast hl
  change _ ≤ z.1 ∧ z.1 ≤ _ ∧ _ ≤ z.2 ∧ z.2 ≤ _ at hz
  rcases Finset.mem_union.mp hi with hi | hi
  · have hJ : i.1.val < 4 := by
      rcases Finset.mem_union.mp hi with hi | hi
      · have P := (Finset.mem_product.mp hi).1
        simp only [Finset.mem_insert,Finset.mem_singleton] at P
        rcases P with H | H <;> rw [H] <;> decide
      · have P := (Finset.mem_product.mp hi).1
        simp only [Finset.mem_insert,Finset.mem_singleton] at P
        rcases P with H | H <;> rw [H] <;> decide
    by_cases hT : i.1 = 0 ∨ i.1 = 2
    · simp only [shieldClosedWindow,ite_eq_left hJ,ite_eq_left hT] at h
      exact (by nlinarith only [h.2.2.1,hz.2.2.2,H] : False)
    · simp only [shieldClosedWindow,ite_eq_left hJ,ite_eq_right hT] at h
      exact (by nlinarith only [h.2.2.2,hz.2.2.1,H] : False)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have h' : z.1 ≤ -4*(l:ℤ) := h.2.1
      nlinarith only [h',hz.1,H]
    · have h' : (8*(k:ℤ)+4)*(l:ℤ) ≤ z.1 := by
        have h₀ : (0+8*(k:ℤ)+5-1)*(l:ℤ) ≤ z.1 := h.1
        linarith only [h₀]
      nlinarith only [h',hz.2.1,H]

theorem shieldOpenWindow_first_coord {l : ℕ} {i : ShieldOpenIndex} {w : Site}
    (h : w ∈ shieldOpenWindow l i) :
    -(10:ℤ)*(l:ℤ) ≤ w.1-(shieldOpenPosition i).2*(l:ℤ) ∧
      w.1-(shieldOpenPosition i).2*(l:ℤ) ≤ (10:ℤ)*(l:ℤ) := by
  change -(10:ℤ)*(l:ℤ) ≤ w.1-(8*i.2)*(l:ℤ) ∧ w.1-(8*i.2)*(l:ℤ) ≤ (10:ℤ)*(l:ℤ)
  have hl : 0 ≤ (l:ℤ) := by positivity
  unfold shieldOpenWindow at h
  split_ifs at h
  · exact ⟨by nlinarith only [h.1,hl],by nlinarith only [h.2.1,hl]⟩
  · exact ⟨by nlinarith only [h.1,hl],by nlinarith only [h.2.1,hl]⟩

theorem shieldClosedWindow_first_coord {k l : ℕ} {i : ShieldClosedIndex} {w : Site}
    (h : w ∈ shieldClosedWindow k l i) :
    -(10:ℤ)*(l:ℤ) ≤ w.1-(shieldClosedPosition k i).2*(l:ℤ) ∧
      w.1-(shieldClosedPosition k i).2*(l:ℤ) ≤ (10:ℤ)*(l:ℤ) := by
  let c := shieldClosedCenter k i
  let r := shieldClosedHalfWidth i
  have hW : (c-r)*(l:ℤ) ≤ w.1 ∧ w.1 ≤ (c+r)*(l:ℤ) := by
    unfold shieldClosedWindow at h
    split_ifs at h <;> exact ⟨h.1,h.2.1⟩
  have hr : r ≤ 10 := by dsimp [r,shieldClosedHalfWidth]; split_ifs <;> norm_num
  have H := mul_le_mul_of_nonneg_right hr (show 0 ≤ (l:ℤ) by positivity)
  change -(10:ℤ)*(l:ℤ) ≤ w.1-c*(l:ℤ) ∧ w.1-c*(l:ℤ) ≤ (10:ℤ)*(l:ℤ)
  exact ⟨by nlinarith only [hW.1,H],by nlinarith only [hW.2,H]⟩

theorem shieldRequirements_card_le {k : ℕ} (hk : 0 < k) :
    (shieldOpenIndices k).card+(shieldClosedIndices k).card ≤ 40*k := by
  let A := ({0} : Finset (Fin 2)) ×ˢ Finset.Icc 1 (k:ℤ)
  let B := ({1} : Finset (Fin 2)) ×ˢ Finset.Icc 1 ((k:ℤ)-1)
  let C := ({0,1} : Finset (Fin 6)) ×ˢ Finset.Icc 0 (4*(k:ℤ)+4)
  let D := ({2,3} : Finset (Fin 6)) ×ˢ Finset.Icc 0 (4*(k:ℤ)+3)
  let E : Finset ShieldClosedIndex := {(4,0),(5,0)}
  have hA : A.card ≤ k := by
    simp only [A,Finset.card_product,Finset.card_singleton,one_mul,Int.card_Icc]
    omega
  have hB : B.card ≤ k := by
    simp only [B,Finset.card_product,Finset.card_singleton,one_mul,Int.card_Icc]
    omega
  have hC : C.card ≤ 2*(4*k+5) := by
    have H : ({0,1} : Finset (Fin 6)).card = 2 := by decide
    simp only [C,Finset.card_product,H,Int.card_Icc]
    omega
  have hD : D.card ≤ 2*(4*k+4) := by
    have H : ({2,3} : Finset (Fin 6)).card = 2 := by decide
    simp only [D,Finset.card_product,H,Int.card_Icc]
    omega
  have hE : E.card ≤ 2 := by dsimp [E]; decide
  have h₁ : (shieldOpenIndices k).card ≤ A.card+B.card := Finset.card_union_le _ _
  have h₂ : (shieldClosedIndices k).card ≤ C.card+D.card+E.card :=
    (Finset.card_union_le (C∪D) E).trans (Nat.add_le_add_right (Finset.card_union_le C D) _)
  omega

#print axioms shieldClosedWindow_disjoint_central
#print axioms shieldRequirements_card_le

end KiwiLean.R404.Triangular

