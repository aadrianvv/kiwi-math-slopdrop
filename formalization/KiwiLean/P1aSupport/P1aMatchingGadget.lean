module

public import KiwiLean.P1aSupport.P1aFractionalHall

@[expose] public section
namespace KiwiLean.P1a
open scoped BigOperators

abbrev MatchLeft (X P C : Type*) := X ⊕ (P × C)
abbrev MatchRight (P C : Type*) (d t : ℕ) := (P × C) ⊕ ((P × Fin d) ⊕ (P × Fin t))

/-- Each cell-color gate gets an auxiliary row. That row either fills its
own gate or a witness slot at the same cell. A point fills a gate of its
own color or a filler slot at its assigned cell. -/
noncomputable def matchingGadget {X P C : Type*} [DecidableEq P] [DecidableEq C]
    {d t : ℕ} (color : X→C) (w g : P → X → ℝ) (W : P → C → ℝ) :
    MatchLeft X P C → MatchRight P C d t → ℝ
  | .inl x, .inl (l,i) => if color x=i then w l x else 0
  | .inl _, .inr (.inl _) => 0
  | .inl x, .inr (.inr (l,_)) => g l x / t
  | .inr u, .inl v => if u=v then 1-W u.1 u.2 else 0
  | .inr u, .inr (.inl (l,_)) => if u.1=l then W u.1 u.2/d else 0
  | .inr _, .inr (.inr _) => 0

theorem matchingGadget_nonneg {X P C : Type*} [DecidableEq P] [DecidableEq C]
    {d t : ℕ} (color : X→C) (w g : P → X → ℝ) (W : P → C → ℝ)
    (hw : ∀ l x,0≤w l x) (hg : ∀ l x,0≤g l x) (hW : ∀ l i,0≤W l i ∧ W l i≤1) :
    ∀ a b, 0≤matchingGadget (d := d) (t := t) color w g W a b := by
  rintro (x | ⟨l,i⟩) (⟨m,j⟩ | (⟨m,j⟩ | ⟨m,j⟩))
  · simp only [matchingGadget]; split <;> first | exact hw _ _ | exact le_rfl
  · exact le_rfl
  · exact div_nonneg (hg _ _) (Nat.cast_nonneg _)
  · simp only [matchingGadget]; split <;> first | exact sub_nonneg.mpr (hW _ _).2 | exact le_rfl
  · simp only [matchingGadget]; split <;> first | exact div_nonneg (hW _ _).1 (Nat.cast_nonneg _) | exact le_rfl
  · exact le_rfl

theorem matchingGadget_col {X P C : Type*} [Fintype X] [Fintype P] [Fintype C]
    [DecidableEq P] [DecidableEq C] {d t : ℕ} (color : X→C) (w g : P → X → ℝ) (W : P → C → ℝ)
    (hW : ∀ l i,W l i = ∑ x, if color x=i then w l x else 0)
    (hd : ∀ l, ∑ i,W l i=d) (ht : ∀ l, ∑ x,g l x=t) :
    ∀ b : MatchRight P C d t, ∑ a : MatchLeft X P C, matchingGadget color w g W a b=1 := by
  rintro (⟨m,j⟩ | (⟨m,j⟩ | ⟨m,j⟩))
  · simp only [Fintype.sum_sum_type,matchingGadget]
    classical
    rw [Fintype.sum_eq_single (m,j)]
    · simp [←hW]
    · intro a ha; simp [ha]
  · simp only [Fintype.sum_sum_type,matchingGadget,Finset.sum_const_zero,zero_add,Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single m]
    · simp [←Finset.sum_div,hd, show (d:ℝ)≠0 by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))]
    · intro q hq; simp [hq]
  · simp only [Fintype.sum_sum_type,matchingGadget,Finset.sum_const_zero,add_zero,←Finset.sum_div,ht]
    exact div_self (by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)))

theorem matchingGadget_row {X P C : Type*} [Fintype X] [Fintype P] [Fintype C]
    [DecidableEq P] [DecidableEq C] {d t : ℕ} (color : X→C) (w g : P → X → ℝ) (W : P → C → ℝ)
    (hd : 0<d) (hg : ∀ l x,0≤g l x)
    (hpoint : ∀ x,∑ l,(w l x+g l x)=1) (ht : ∀ l, ∑ x,g l x=t) :
    ∀ a : MatchLeft X P C, ∑ b : MatchRight P C d t, matchingGadget color w g W a b=1 := by
  rintro (x | ⟨l,i⟩)
  · simp only [Fintype.sum_sum_type,matchingGadget,Finset.sum_const_zero,zero_add,Fintype.sum_prod_type]
    have mw (l : P) : (∑ i, if color x=i then w l x else 0) = w l x := by
      exact Fintype.sum_eq_single (color x) (fun j hj => by simp [Ne.symm hj]) |>.trans (by simp)
    simp_rw [mw]
    have mg (l : P) : (∑ _ : Fin t, g l x / t) = g l x := by
      by_cases h : t=0
      · subst t
        have hle := Finset.single_le_sum (f := g l) (fun x _ => hg l x) (Finset.mem_univ x)
        simp only [ht,Nat.cast_zero] at hle
        simp [le_antisymm hle (hg l x)]
      · simp [Finset.sum_const,nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast h : (t:ℝ)≠0)]
    simp_rw [mg]
    rw [←Finset.sum_add_distrib,hpoint]
  · simp only [Fintype.sum_sum_type,matchingGadget,Finset.sum_const_zero,add_zero]
    rw [Fintype.sum_eq_single (l,i)]
    · simp only [ite_true, Fintype.sum_prod_type]
      rw [Fintype.sum_eq_single l]
      · simp [Finset.sum_const,nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : (d:ℝ)≠0)]
      · intro m hm; simp [Ne.symm hm]
    · intro v hv; simp [Ne.symm hv]

theorem matchingGadget_bijection {X P C : Type*} [Fintype X] [Fintype P] [Fintype C]
    [DecidableEq P] [DecidableEq C] {d t : ℕ} (color : X→C) (w g : P → X → ℝ) (W : P → C → ℝ)
    (hd : 0<d) (hw : ∀ l x,0≤w l x) (hg : ∀ l x,0≤g l x) (hb : ∀ l i,0≤W l i ∧ W l i≤1)
    (hW : ∀ l i,W l i = ∑ x, if color x=i then w l x else 0)
    (hWd : ∀ l, ∑ i,W l i=d) (hpoint : ∀ x,∑ l,(w l x+g l x)=1) (ht : ∀ l, ∑ x,g l x=t) :
    ∃ f : MatchLeft X P C → MatchRight P C d t, Function.Bijective f ∧
      ∀ a,0<matchingGadget color w g W a (f a) := by
  let v : MatchLeft X P C → MatchRight P C d t → ℝ := matchingGadget color w g W
  have hn := matchingGadget_nonneg (d := d) (t := t) color w g W hw hg hb
  have hl := matchingGadget_row (d := d) (t := t) color w g W hd hg hpoint ht
  have hr := matchingGadget_col (d := d) (t := t) color w g W hW hWd ht
  obtain ⟨f,hi,hs⟩ := matching_of_fractional v hn hl (fun b => (hr b).le)
  refine ⟨f,(Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,?_⟩,hs⟩
  have hcard : (Fintype.card (MatchLeft X P C):ℝ) = Fintype.card (MatchRight P C d t) := calc
    _ = ∑ a,∑ b,v a b := by change _ = ∑ a, ∑ b,matchingGadget color w g W a b; simp [hl]
    _ = ∑ b,∑ a,v a b := Finset.sum_comm
    _ = _ := by change (∑ b,∑ a,matchingGadget color w g W a b) = _; simp [hr]
  exact_mod_cast hcard

#print axioms matchingGadget_bijection
#print axioms matchingGadget_row
#print axioms matchingGadget_col
end KiwiLean.P1a
