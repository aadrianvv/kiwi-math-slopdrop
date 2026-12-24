import KiwiLean.P6b.ExactFanSupport

/-! A rank key for the word formed by moving the center across
exactly q positions of the adjacent block. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

variable {k n q : ℕ} {m : Fin k → ℕ} {a b : Fin k}

def FanBoundary (a b : Fin k) := a.val+1 = b.val ∨ b.val+1 = a.val

theorem FanBoundary.ne (h : FanBoundary a b) : a ≠ b := by
  unfold FanBoundary at h
  omega

private theorem number_key {X : Type} [Fintype X] (hn : Fintype.card X = n)
    (key : X → ℕ ×ₗ ℕ) (hi : Function.Injective key) :
    ∃ f : X ≃ Fin n, ∀ x y, f x < f y ↔ key x < key y := by
  let _ := LinearOrder.lift' key hi
  let g := (monoEquivOfFin X hn).symm
  exact ⟨g.toEquiv,fun _ _ ↦ g.lt_iff_lt⟩

private theorem realize_key (hn : Fintype.card (Blocks m) = n)
    (key : Blocks m → ℕ ×ₗ ℕ) (hi : Function.Injective key)
    (hm : ∀ a, StrictMono (fun i : Fin (m a) ↦ key ⟨a,i⟩)) :
    ∃ w : Interleaving m n, ∀ x y, sorted w.property x < sorted w.property y ↔ key x < key y := by
  obtain ⟨g,he⟩ := number_key hn key hi
  have hg (a) : StrictMono (fun i : Fin (m a) ↦ g ⟨a,i⟩) :=
    fun _ _ h ↦ (he _ _).mpr (hm a h)
  refine ⟨⟨paint g,paint_mem _⟩,fun x y ↦ ?_⟩
  rw [sorted_paint _ hg]
  exact he x y

private def plain (x : Blocks m) : ℕ ×ₗ ℕ := toLex (x.1.val,2*x.2.val+1)

private theorem plain_inj : Function.Injective (plain (m := m)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have h₁ : a.val = b.val := congrArg (fun z : ℕ ×ₗ ℕ ↦ (ofLex z).1) h
  have h₂ : 2*i.val+1 = 2*j.val+1 := congrArg (fun z : ℕ ×ₗ ℕ ↦ (ofLex z).2) h
  obtain rfl := Fin.ext h₁
  exact congrArg (Sigma.mk a) (Fin.ext (by omega))

theorem empty_word (hn : Fintype.card (Blocks m) = n) :
    ∃ w : Interleaving m n, ∀ σ, wordSupport w σ = ∅ := by
  obtain ⟨w,hw⟩ := realize_key hn plain plain_inj (by
    intro a i j h
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,show 2*i.val+1 < 2*j.val+1 by omega⟩))
  refine ⟨w,fun σ ↦ eq_empty_of_forall_notMem ?_⟩
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := mem_wordSupport.mp h
  exact ((hw _ _).mp hy).not_gt (Prod.Lex.toLex_lt_toLex.mpr (.inl (Fin.lt_def.mp hx)))

private def shiftKey (m : Fin k → ℕ) (a b : Fin k) (p : Fin (m a)) (r : ℕ) (x : Blocks m) :
    ℕ ×ₗ ℕ := if x = ⟨a,p⟩ then toLex (b.val,2*r) else plain x

private theorem shift_inj (p : Fin (m a)) (b : Fin k) (r : ℕ) :
    Function.Injective (shiftKey m a b p r) := by
  intro x y he
  by_cases hx : x = ⟨a,p⟩ <;> by_cases hy : y = ⟨a,p⟩
  · exact hx.trans hy.symm
  · rw [shiftKey,shiftKey,ite_eq_left hx,ite_eq_right hy] at he
    have hh : 2*r = 2*y.2.val+1 := congrArg (fun z : ℕ ×ₗ ℕ ↦ (ofLex z).2) he
    omega
  · rw [shiftKey,shiftKey,ite_eq_right hx,ite_eq_left hy] at he
    have hh : 2*x.2.val+1 = 2*r := congrArg (fun z : ℕ ×ₗ ℕ ↦ (ofLex z).2) he
    omega
  · rw [shiftKey,shiftKey,ite_eq_right hx,ite_eq_right hy] at he
    exact plain_inj he

private theorem shift_strict (p : Fin (m a)) (r : ℕ)
    (hp : (a.val+1 = b.val ∧ p.val+1 = m a) ∨ (b.val+1 = a.val ∧ p.val = 0)) :
    ∀ c, StrictMono (fun i : Fin (m c) ↦ shiftKey m a b p r ⟨c,i⟩) := by
  intro c i j hij
  dsimp only
  by_cases hx : (⟨c,i⟩ : Blocks m) = ⟨a,p⟩
  · have hy : (⟨c,j⟩ : Blocks m) ≠ ⟨a,p⟩ := fun h ↦
      hij.ne (eq_of_heq (Sigma.mk.inj (hx.trans h.symm)).2)
    rw [shiftKey,shiftKey,ite_eq_left hx,ite_eq_right hy]
    have hca : c = a := congrArg Sigma.fst hx
    subst a
    have hh : i = p := eq_of_heq (Sigma.mk.inj hx).2
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (show b.val < c.val by omega))
  by_cases hy : (⟨c,j⟩ : Blocks m) = ⟨a,p⟩
  · rw [shiftKey,shiftKey,ite_eq_right hx,ite_eq_left hy]
    have hca : c = a := congrArg Sigma.fst hy
    subst a
    have hh : j = p := eq_of_heq (Sigma.mk.inj hy).2
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (show c.val < b.val by omega))
  rw [shiftKey,shiftKey,ite_eq_right hx,ite_eq_right hy]
  exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,show 2*i.val+1 < 2*j.val+1 by omega⟩)

private theorem prefix_card {r l : ℕ} (h : r ≤ l) :
    (univ.filter (fun i : Fin l ↦ i.val < r)).card = r := by
  rcases h.eq_or_lt with rfl|h
  · simp
  · have hh : univ.filter (fun i : Fin l ↦ i.val < r) = Iio (⟨r,h⟩ : Fin l) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def]
    rw [hh,Fin.card_Iio]

private theorem shift_word (hn : Fintype.card (Blocks m) = n)
    (p : Fin (m a)) (r : ℕ)
    (hp : (a.val+1 = b.val ∧ p.val+1 = m a) ∨ (b.val+1 = a.val ∧ p.val = 0)) :
    ∃ w : Interleaving m n, wordSupport w 1 = fan m a b p
      (univ.filter fun j ↦ if a < b then j.val < r else r ≤ j.val) := by
  obtain ⟨w,hw⟩ := realize_key hn _ (shift_inj p b r) (shift_strict p r hp)
  refine ⟨w,?_⟩
  ext ⟨x,y⟩
  have hinv : (x,y) ∈ wordSupport w 1 ↔ x.1 < y.1 ∧
      shiftKey m a b p r y < shiftKey m a b p r x := by
    exact mem_wordSupport.trans (and_congr_right fun _ ↦ hw y x)
  rw [hinv,mem_fan]
  constructor
  · rintro ⟨hlt,hin⟩
    by_cases hx : x = ⟨a,p⟩
    · subst x
      have hy : y ≠ ⟨a,p⟩ := fun he ↦ hlt.ne (congrArg Sigma.fst he).symm
      rw [shiftKey,shiftKey,ite_eq_right hy,ite_eq_left rfl,plain,Prod.Lex.toLex_lt_toLex] at hin
      obtain ⟨c,j⟩ := y
      change a < c at hlt
      change c.val < b.val ∨ c.val = b.val ∧ 2*j.val+1 < 2*r at hin
      obtain rfl : c = b := by omega
      refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [ite_eq_left hlt]; omega
      · rw [link,ite_eq_left hlt]
    by_cases hy : y = ⟨a,p⟩
    · subst y
      rw [shiftKey,shiftKey,ite_eq_left rfl,ite_eq_right hx,plain,Prod.Lex.toLex_lt_toLex] at hin
      obtain ⟨c,j⟩ := x
      change c < a at hlt
      change b.val < c.val ∨ b.val = c.val ∧ 2*r < 2*j.val+1 at hin
      obtain rfl : c = b := by omega
      refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [ite_eq_right hlt.not_gt]; omega
      · rw [link,ite_eq_right hlt.not_gt]
    rw [shiftKey,shiftKey,ite_eq_right hy,ite_eq_right hx] at hin
    exact (hin.not_gt (Prod.Lex.toLex_lt_toLex.mpr (.inl (Fin.lt_def.mp hlt)))).elim
  · rintro ⟨j,hj,he⟩
    have hh := (mem_filter.mp hj).2
    have hne : (⟨b,j⟩ : Blocks m) ≠ ⟨a,p⟩ := by
      intro h
      have : b = a := congrArg Sigma.fst h
      omega
    by_cases h : a < b
    · rw [link,ite_eq_left h] at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [ite_eq_left h] at hh
      refine ⟨h,?_⟩
      rw [shiftKey,shiftKey,ite_eq_right hne,ite_eq_left rfl]
      exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,show 2*j.val+1 < 2*r by omega⟩)
    · rw [link,ite_eq_right h] at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [ite_eq_right h] at hh
      refine ⟨show b < a by omega,?_⟩
      rw [shiftKey,shiftKey,ite_eq_left rfl,ite_eq_right hne]
      exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,show 2*r < 2*j.val+1 by omega⟩)

theorem fan_word (hn : Fintype.card (Blocks m) = n) (hab : FanBoundary a b)
    (ha : 0 < m a) (hq : q ≤ m b) :
    ∃ (w : Interleaving m n) (p : Fin (m a)) (T : Finset (Fin (m b))),
      T.card = q ∧ wordSupport w 1 = fan m a b p T := by
  rcases hab with hab|hab
  · let p : Fin (m a) := ⟨m a-1,by omega⟩
    obtain ⟨w,hw⟩ := shift_word (b := b) hn p q (.inl ⟨hab,Nat.sub_add_cancel ha⟩)
    have h : a < b := by omega
    simp only [ite_eq_left h] at hw
    exact ⟨w,p,_,prefix_card hq,hw⟩
  · let p : Fin (m a) := ⟨0,ha⟩
    obtain ⟨w,hw⟩ := shift_word (b := b) hn p (m b-q) (.inr ⟨hab,rfl⟩)
    have h : ¬ a < b := by omega
    simp only [ite_eq_right h] at hw
    refine ⟨w,p,_,?_,hw⟩
    have hc := prefix_card (Nat.sub_le (m b) q)
    have hd := card_filter_add_card_filter_not (s := (univ : Finset (Fin (m b))))
      (fun j ↦ j.val < m b-q)
    simp only [not_lt,card_univ,Fintype.card_fin] at hd
    omega

#print axioms empty_word
#print axioms fan_word
end
end KiwiLean.P6b.Exact
