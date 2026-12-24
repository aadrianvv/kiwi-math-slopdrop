import KiwiLean.P6b.ExactFanOrder
import KiwiLean.P6b.ExactFanEquality

/-! Any admissible list and chosen ordered pair give an actual upper
fan candidate at the required comparison count. No smallness hypothesis
or nonstar estimate enters this direction. -/
namespace KiwiLean.P6b.Exact
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

variable {k n d : ℕ} {u : ℝ} {a b : Fin k} {m : Fin k → ℕ}

private theorem first_two (hab : a ≠ b) :
    ∃ (i j : Fin k) (r : Equiv.Perm (Fin k)), FanBoundary i j ∧ r i = a ∧ r j = b := by
  have hk : 1 < k := by omega
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,hk⟩
  have hij : FanBoundary i j := Or.inl rfl
  let f : Bool → Fin k := fun z ↦ if z then i else j
  let g : Bool → Fin k := fun z ↦ if z then a else b
  have hf : Function.Injective f := by
    intro x y he
    cases x <;> cases y
    · rfl
    · exact (hij.ne he.symm).elim
    · exact (hij.ne he).elim
    · rfl
  have hg : Function.Injective g := by
    intro x y he
    cases x <;> cases y
    · rfl
    · exact (hab he.symm).elim
    · exact (hab he).elim
    · rfl
  obtain ⟨r,hr⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨i,j,r,hij,hr true,hr false⟩

private theorem adjacent_candidate (hab : FanBoundary a b)
    (ha : 0 < m a) (ht : d ≤ m b)
    (hn : ∑ i, m i = n) (he : crossCount m = targetEdges u n + d) :
    ∃ l, Realizes n (targetEdges u n) l ∧
      (l:ℝ) = layerBase m * (1+starGain (m a) (m b) d) := by
  obtain ⟨T,_,hc⟩ := exists_subset_card_eq
    (show d ≤ (univ : Finset (Fin (m b))).card by rw [card_univ,Fintype.card_fin]; exact ht)
  let p : Fin (m a) := ⟨0,ha⟩
  have hb : Fintype.card (Blocks m) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,hn]
  let e : Blocks m ≃ Fin n := Fintype.equivFinOfCardEq hb
  let _ := fanOrder e hab p T
  let _ : Nonempty (Fin n) := ⟨e ⟨a,p⟩⟩
  obtain ⟨hs,hD⟩ := fan_order_data e hab p T
  have ho : ∀ x y, (x,y) ∈ omissions e → x.1.val + 1 = y.1.val := by
    rw [hD]
    exact fan_adjacent hab p T
  let c := paint e
  have hcolor (x : Blocks m) : c (e x) = x.1 := by
    obtain ⟨i,j⟩ := x
    exact paint_apply e i j
  have hsize : (fun i ↦ (colorPart c i).card) = m := by
    funext i
    have hh : colorPart c i = letter (paint e) i := by
      ext x
      simp only [colorPart,mem_filter,mem_univ,true_and,mem_letter,c]
    rw [hh]
    exact mem_words.mp (paint_mem e) i
  have hi : internalCount (compGraph (Fin n)) c = 0 := by
    refine (internal_zero _ _).mpr ?_
    intro x y h
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [hcolor,hcolor]
    exact h.elim (fun h ↦ (hs _ _ h).ne) (fun h ↦ (hs _ _ h).ne')
  have hd : missingCount (compGraph (Fin n)) c = d := by
    rw [← card_omissions e c (Equiv.refl _) hcolor hs,hD,card_fan,hc]
  have hcount := cross_balance (compGraph (Fin n)) c
  rw [compare_edges,hd,hsize,he,hi,add_zero] at hcount
  have hv := fan_extensions e hs ho hab p T hD
  rw [hc,Nat.cast_prod] at hv
  refine ⟨extensions (Fin n),⟨Fin n,inferInstance,inferInstance,inferInstance,
    Fintype.card_fin _,Nat.add_right_cancel hcount,rfl⟩,?_⟩
  have hp : 0 < layerBase m := prod_pos (fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
  exact ((div_eq_iff hp.ne').mp hv).trans (mul_comm _ _)

theorem feasible_fan (m : Fin k → ℕ) (hab : a ≠ b) (hs : m b ≤ m a)
    (hd : 1 ≤ d) (ht : d ≤ m b) (hn : ∑ i, m i = n)
    (he : crossCount m = targetEdges u n + d) :
    ∃ l, Realizes n (targetEdges u n) l ∧
      (l:ℝ) = layerBase m * (1+starGain (m a) (m b) d) := by
  obtain ⟨i,j,r,hij,hi,hj⟩ := first_two hab
  have hn' : ∑ z, m (r z) = n := (Equiv.sum_comp r m).trans hn
  have he' : crossCount (m ∘ r) = targetEdges u n + d := by
    rw [← he,crossCount,crossCount]
    simp only [Function.comp_apply,Equiv.sum_comp r m,Equiv.sum_comp r (fun x ↦ (m x)^2)]
  have hp : layerBase (m ∘ r) = layerBase m :=
    Equiv.prod_comp r (fun x ↦ ((m x).factorial:ℝ))
  have hh := adjacent_candidate (m := m ∘ r) hij (d := d)
    (by rw [Function.comp_apply,hi]; omega) (by rwa [Function.comp_apply,hj]) hn' he'
  rwa [hp,Function.comp_apply,Function.comp_apply,hi,hj] at hh

#print axioms feasible_fan
end
end KiwiLean.P6b.Exact
