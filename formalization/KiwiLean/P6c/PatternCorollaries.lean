import KiwiLean.P6c.JoinAffine
import KiwiLean.P6c.GlobalInteger
import KiwiLean.P6c.RegimeParameters

/-! Two consequences of the explicit patterns: the center-star capacity
and separation of the two degree prescriptions, even after relabeling. -/
namespace KiwiLean.P6c
open Finset Structure
noncomputable section

/-- A directed star has at most one comparison for each nonpivot point. -/
theorem starComparisons.capacity {V : Type} [Fintype V] [PartialOrder V]
    (h : starComparisons V) : comparisonCount V ≤ Fintype.card V - 1 := by
  classical
  rw [← edges_univ]
  rcases h with h | ⟨v,h|h⟩
  · have emp : edges (univ : Finset V) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y⟩ hp
      exact h x y (mem_edges.mp hp).2.2
    rw [emp,card_empty]
    exact Nat.zero_le _
  · have sub : edges univ ⊆ ({v} : Finset V) ×ˢ (univ.erase v) := by
      rintro ⟨x,y⟩ hp
      have hxy := (mem_edges.mp hp).2.2
      have hx := h x y hxy
      exact mem_product.mpr ⟨mem_singleton.mpr hx,
        mem_erase.mpr ⟨fun hy ↦ hxy.ne (hx.trans hy.symm),mem_univ _⟩⟩
    simpa only [card_product,card_singleton,card_erase_of_mem (mem_univ v),
      card_univ,one_mul] using card_le_card sub
  · have sub : edges univ ⊆ (univ.erase v) ×ˢ ({v} : Finset V) := by
      rintro ⟨x,y⟩ hp
      have hxy := (mem_edges.mp hp).2.2
      have hy := h x y hxy
      exact mem_product.mpr ⟨mem_erase.mpr ⟨fun hx ↦ hxy.ne (hx.trans hy.symm),mem_univ _⟩,
        mem_singleton.mpr hy⟩
    simpa only [card_product,card_singleton,card_erase_of_mem (mem_univ v),
      card_univ,mul_one] using card_le_card sub

/-- At or above the center count all surplus comparisons lie on the leaves. -/
theorem Join.Pattern.surplus_on_leaves {V : Type} [Fintype V] [PartialOrder V]
    [DecidableEq V] {C : Finset V} {c : ℕ} (h : Join.Pattern C c)
    (hc : 0 < c) (hle : C.card ≤ c) :
    comparisonCount ↥C = 0 ∧ comparisonCount ↥(Cᶜ) = c := by
  obtain ⟨_,_,hs,hz,hstar,_⟩ := h
  have hb := hstar.capacity
  rw [Fintype.card_coe] at hb
  rcases Nat.mul_eq_zero.mp hz with h₀ | h₀ <;> omega

/-- The nonintegral slope gives a growing shortage. Eventually the
concentrated profile has spread at least two, while every permutation of
the rounded profile has spread at most one. -/
theorem Global.eventual_profiles_distinct (r : ℕ) (a b : ℚ) (hr : 2 ≤ r)
    (ha : a < (r:ℚ)) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → (m:ℚ) = a*n+b →
      ∀ e : Equiv.Perm (Fin r),
        (fun i : Fin r ↦ if i.val = r-1 then m-(r-1)*(n-r) else n-r) ≠
          Global.rounded r m ∘ e := by
  obtain ⟨M,_,hM⟩ := affine_eventual_shortfall r a (b+1) ha
  refine ⟨max M (r+2),?_⟩
  intro n m hn hm e he
  have hs := hM n (m+1) (by omega) (by rw [Nat.cast_add,Nat.cast_one,hm]; ring)
  have heq : (r-1)*(n-r)+(n-r) = r*(n-r) := by
    rw [← Nat.succ_mul, show (r-1).succ = r by omega]
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨r-1,by omega⟩
  have h₁ : n-r = Global.rounded r m (e i) := by
    simpa only [ite_eq_right (show i.val ≠ r-1 by change 0 ≠ r-1; omega),Function.comp_apply]
      using congrFun he i
  have h₂ : m-(r-1)*(n-r) = Global.rounded r m (e j) := by
    simpa only [ite_eq_left (show j.val = r-1 from rfl),Function.comp_apply] using congrFun he j
  have hb : Global.rounded r m (e i) ≤ Global.rounded r m (e j) + 1 := by
    unfold Global.rounded
    split_ifs <;> omega
  omega

#print axioms starComparisons.capacity
#print axioms Join.Pattern.surplus_on_leaves
#print axioms Global.eventual_profiles_distinct
end
end KiwiLean.P6c
