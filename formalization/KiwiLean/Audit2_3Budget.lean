module

public import KiwiLean.Audit2_3Basic

/-! Exact fractional accounting for quintic shadows of a sextic cover. -/

@[expose] public section
namespace KiwiLean.Audit2_3

open Finset
variable {α : Type*} [DecidableEq α]

/-- An amount charged only to one exponent type. -/
def shapeCharge (b t : Multiset ℕ) (w : ℕ) : ℕ := if b = t then w else 0

/-- The original fractional quintic weights, multiplied by 144. -/
def quinticWeight (b : Multiset ℕ) : ℕ :=
  shapeCharge b [1,1,1,1,1] 24 +
  shapeCharge b [2,1,1,1] 30 +
  shapeCharge b [2,2,1] 42 +
  shapeCharge b [3,1,1] 38 +
  shapeCharge b [3,2] 64 +
  shapeCharge b [4,1] 53 +
  shapeCharge b [5] 91

/-- The four nonzero slacks in the sextic shadow weight table. -/
def sexticSlack (b : Multiset ℕ) : ℕ :=
  shapeCharge b [2,2,2] 18 +
  shapeCharge b [3,3] 16 +
  shapeCharge b [4,2] 27 +
  shapeCharge b [6] 53

/-- Total slack over the selected sextics. -/
def sexticCharges (C : Finset (Sym α 6)) : ℕ :=
  18 * typeCount C [2,2,2] + 16 * typeCount C [3,3] + 27 * typeCount C [4,2] + 53 * typeCount C [6]

/-- Decrease one exponent in a multiset of positive exponents. -/
def eraseExponent (b : Multiset ℕ) (k : ℕ) : Multiset ℕ :=
  if k = 1 then b.erase k else (k - 1) ::ₘ b.erase k

private def multisetShape (m : Multiset α) : Multiset ℕ :=
  m.toFinset.val.map (fun i => m.count i)

private theorem multisetShape_erase (m : Multiset α) (a : α) (ha : a ∈ m) :
    multisetShape (m.erase a) = eraseExponent (multisetShape m) (m.count a) := by
  let L := m.toFinset.erase a
  have hn : a ∉ L := Finset.notMem_erase a _
  have hm : m.toFinset.val = a ::ₘ L.val := by
    rw [← Finset.insert_val_of_notMem hn, Finset.insert_erase (Multiset.mem_toFinset.mpr ha)]
  have hpos : 0 < m.count a := Multiset.count_pos.mpr ha
  have hrest : (m.erase a).toFinset.erase a = L := by
    ext x
    simp only [L, Finset.mem_erase, Multiset.mem_toFinset]
    by_cases hx : x = a
    · simp [hx]
    · rw [and_iff_right hx, and_iff_right hx, ← Multiset.count_pos, ← Multiset.count_pos,
        Multiset.count_erase_of_ne hx]
  have hmap : L.val.map (fun x => (m.erase a).count x) = L.val.map (fun x => m.count x) := by
    apply Multiset.map_congr rfl
    intro x hx
    exact Multiset.count_erase_of_ne (Finset.mem_erase.mp hx).1 _
  have hshape : multisetShape m = m.count a ::ₘ L.val.map (fun x => m.count x) := by
    rw [multisetShape, hm, Multiset.map_cons]
  rw [hshape, eraseExponent, Multiset.erase_cons_head]
  by_cases h : m.count a = 1
  · have ha' : a ∉ (m.erase a).toFinset := by
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, Multiset.count_erase_self, h]
      decide
    rw [ite_eq_left h, multisetShape, ← hmap, ← hrest, Finset.erase_eq_of_notMem ha']
  · have ha' : a ∈ (m.erase a).toFinset := by
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, Multiset.count_erase_self]
      omega
    have he : (m.erase a).toFinset.val = a ::ₘ L.val := by
      rw [← Finset.insert_val_of_notMem hn, ← hrest, Finset.insert_erase ha']
    rw [ite_eq_right h, multisetShape, he, Multiset.map_cons, Multiset.count_erase_self, hmap]

/-- Erasing a variable has exactly the expected effect on the exponent partition. -/
theorem shape_erase (m : Sym α 6) (a : α) (ha : a ∈ m) :
    shape (m.erase a ha) = eraseExponent (shape m) (m.val.count a) :=
  multisetShape_erase m.val a ha

private def shapeShadowWeight (b : Multiset ℕ) : ℕ :=
  (b.map fun k => quinticWeight (eraseExponent b k)).sum

private def compositions : ℕ → ℕ → List (List ℕ)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => [[]]
  | fuel + 1, n + 1 => (List.range (n + 1)).flatMap fun k =>
      (compositions fuel (n - k)).map (fun l => (k + 1) :: l)

private theorem mem_compositions (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a)
    {fuel : ℕ} (hf : l.sum ≤ fuel) : l ∈ compositions fuel l.sum := by
  induction l generalizing fuel with
  | nil => cases fuel <;> simp [compositions]
  | cons a l ih =>
    have ha := hpos a List.mem_cons_self
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    have hs : k + 1 + l.sum = (k + l.sum) + 1 := by omega
    simp only [List.sum_cons] at hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hl : l ∈ compositions fuel l.sum := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
        (by omega)
      rw [List.sum_cons, hs, compositions]
      exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), List.mem_map.mpr
        ⟨l, by rwa [Nat.add_sub_cancel_left], rfl⟩⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sextic_composition_table :
    ∀ l ∈ compositions 6 6, shapeShadowWeight l + sexticSlack l = 144 := by decide

/-- Each sextic shape has a fixed 144-point budget, split between shadow
weights and its listed slack. The finite calculation is over compositions of six. -/
private theorem sextic_shape_table (b : Multiset ℕ) (hpos : ∀ x ∈ b, 0 < x) (hs : b.sum = 6) :
    shapeShadowWeight b + sexticSlack b = 144 := by
  let l := b.toList
  have he : (l : Multiset ℕ) = b := Multiset.coe_toList b
  have hl : l.sum = 6 := by
    change (l : Multiset ℕ).sum = 6
    rwa [he]
  have hm := mem_compositions l (fun x hx => hpos x (he ▸ Multiset.mem_coe.mpr hx)) hl.le
  rw [hl] at hm
  simpa only [he] using sextic_composition_table l hm

variable [Fintype α]

/-- Total fractional weight of the entire degree-five layer. -/
def totalQuinticWeight (α : Type*) [DecidableEq α] [Fintype α] : ℕ :=
  ∑ q : Sym α 5, quinticWeight (shape q)

/-- Exact excess-incidence charge, grouped by quintic exponent type. -/
def surplusCharges (C : Finset (Sym α 6)) : ℕ :=
  24 * typeSurplus C [1,1,1,1,1] + 30 * typeSurplus C [2,1,1,1] +
    42 * typeSurplus C [2,2,1] + 38 * typeSurplus C [3,1,1] +
    64 * typeSurplus C [3,2] + 53 * typeSurplus C [4,1] + 91 * typeSurplus C [5]

/-- The five surplus terms that are used by the integer defect inequalities. -/
def usedSurplusCharges (C : Finset (Sym α 6)) : ℕ :=
  42 * typeSurplus C [2,2,1] + 38 * typeSurplus C [3,1,1] +
    64 * typeSurplus C [3,2] + 53 * typeSurplus C [4,1] + 91 * typeSurplus C [5]

omit [Fintype α] in
private theorem sum_shapeCharge {r : ℕ} (C : Finset (Sym α r)) (b : Multiset ℕ) (k : ℕ) :
    (∑ m ∈ C, shapeCharge (shape m) b k) = k * typeCount C b := by
  rw [typeCount]
  simp only [shapeCharge, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact Nat.mul_comm _ _

omit [Fintype α] in
private theorem sum_shapeCharge_weighted {r : ℕ} (C : Finset (Sym α r)) (b : Multiset ℕ)
    (k : ℕ) (x : Sym α r → ℕ) :
    (∑ m ∈ C, shapeCharge (shape m) b k * x m) = k * ∑ m ∈ C.filter (fun m => shape m = b), x m := by
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : shape m = b <;> simp [shapeCharge, hm]

omit [Fintype α] in
theorem sexticSlack_sum (C : Finset (Sym α 6)) :
    (∑ m ∈ C, sexticSlack (shape m)) = sexticCharges C := by
  simp only [sexticSlack, sexticCharges, sum_add_distrib, sum_shapeCharge]

theorem quinticSurplus_sum (C : Finset (Sym α 6)) :
    (∑ q : Sym α 5, quinticWeight (shape q) * surplus C q) = surplusCharges C := by
  simp only [quinticWeight, surplusCharges, add_mul, sum_add_distrib, sum_shapeCharge_weighted, typeSurplus]

omit [Fintype α] in
private theorem shape_pos {r : ℕ} (m : Sym α r) : ∀ k ∈ shape m, 0 < k := by
  intro k hk
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hk
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)

omit [Fintype α] in
private theorem shape_sum {r : ℕ} (m : Sym α r) : (shape m).sum = r := by
  exact (Multiset.toFinset_sum_count_eq m.val).trans m.property

/-- The exact local sextic table, accounting for each distinct erased variable once. -/
theorem sextic_local_budget (m : Sym α 6) :
    (∑ q ∈ shadow m, quinticWeight (shape q)) + sexticSlack (shape m) = 144 := by
  let f : {a : α // a ∈ m} → ℕ := fun a => quinticWeight (shape (m.erase a.val a.property))
  have hshadow : (∑ q ∈ shadow m, quinticWeight (shape q)) = ∑ a, f a := by
    rw [← Finset.sum_coe_sort]
    exact (Fintype.sum_equiv (shadowEquiv m) f (fun q => quinticWeight (shape q.val))
      (by intro a; rfl)).symm
  have hmap : (∑ a, f a) = shapeShadowWeight (shape m) := by
    let g (a : α) := quinticWeight (eraseExponent (shape m) (m.val.count a))
    have hval : (∑ a : {a // a ∈ m}, f a) = ∑ a : {a // a ∈ m}, g a.val := by
      apply Finset.sum_congr rfl
      intro a _
      change quinticWeight (shape (m.erase a.val a.property)) = _
      rw [shape_erase]
    rw [hval]
    let e : {a // a ∈ m} ≃ {a // a ∈ m.val.toFinset} :=
      Equiv.subtypeEquivRight (fun _ => Multiset.mem_toFinset.symm)
    rw [Fintype.sum_equiv e (fun a => g a.val) (fun a => g a.val) (by intro a; rfl),
      Finset.sum_coe_sort]
    change (m.val.toFinset.val.map g).sum = _
    unfold shapeShadowWeight shape
    rw [Multiset.map_map]
    rfl
  rw [hshadow, hmap]
  exact sextic_shape_table _ (shape_pos m) (shape_sum m)

/-- Double counting with the local table gives the exact cover equation. -/
theorem fractional_budget_of_local (C : Finset (Sym α 6)) (hC : IsCover C)
    (hlocal : ∀ m : Sym α 6, (∑ q ∈ shadow m, quinticWeight (shape q)) + sexticSlack (shape m) = 144) :
    144 * C.card = totalQuinticWeight α + sexticCharges C + surplusCharges C := by
  have hm (q : Sym α 5) : multiplicity C q = 1 + surplus C q := by
    unfold surplus
    have := hC q
    omega
  have hi := weighted_incidence C (fun q => quinticWeight (shape q))
  have hl : (∑ m ∈ C, ((∑ q ∈ shadow m, quinticWeight (shape q)) + sexticSlack (shape m))) =
      ∑ _m ∈ C, (144 : ℕ) := Finset.sum_congr rfl (fun m _ => hlocal m)
  rw [Finset.sum_add_distrib, sexticSlack_sum, ← hi] at hl
  simp_rw [hm, mul_add, mul_one, sum_add_distrib, quinticSurplus_sum] at hl
  rw [sum_const, nsmul_eq_mul] at hl
  calc
    144 * C.card = C.card * 144 := Nat.mul_comm _ _
    _ = totalQuinticWeight α + surplusCharges C + sexticCharges C := hl.symm
    _ = _ := Nat.add_right_comm _ _ _

/-- In a unique cover every surplus term is zero. -/
theorem surplusCharges_zero (C : Finset (Sym α 6)) (hC : ∀ q, multiplicity C q = 1) :
    surplusCharges C = 0 := by
  simp only [← quinticSurplus_sum, surplus, hC, Nat.sub_self, Nat.mul_zero, sum_const_zero]

/-- The two unused overlap charges are nonnegative. -/
theorem usedSurplusCharges_le (C : Finset (Sym α 6)) :
    usedSurplusCharges C ≤ surplusCharges C := by
  unfold usedSurplusCharges surplusCharges
  omega

/-- The complete fractional accounting equation for a cover. -/
theorem fractional_budget (C : Finset (Sym α 6)) (hC : IsCover C) :
    144 * C.card = totalQuinticWeight α + sexticCharges C + surplusCharges C :=
  fractional_budget_of_local C hC sextic_local_budget

/-- The accounting equation for a cover with no overlaps. -/
theorem fractional_budget_exact (C : Finset (Sym α 6)) (hC : ∀ q, multiplicity C q = 1) :
    144 * C.card = totalQuinticWeight α + sexticCharges C := by
  have hb := fractional_budget C (fun q => by rw [hC q]; decide)
  rwa [surplusCharges_zero C hC, Nat.add_zero] at hb

/-- The budget after dropping the two excess terms absent from the integer argument. -/
theorem fractional_budget_lower (C : Finset (Sym α 6)) (hC : IsCover C) :
    totalQuinticWeight α + sexticCharges C + usedSurplusCharges C ≤ 144 * C.card := by
  rw [fractional_budget C hC]
  exact Nat.add_le_add_left (usedSurplusCharges_le C) _

#print axioms sextic_local_budget
#print axioms fractional_budget
#print axioms fractional_budget_exact
#print axioms fractional_budget_lower

end KiwiLean.Audit2_3
