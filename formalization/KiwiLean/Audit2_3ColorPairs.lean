module
public import KiwiLean.Audit2_3ColorTypes
public import KiwiLean.Audit2_3Color
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
public section
namespace KiwiLean.Audit2_3
open Finset
variable (n : ℕ)

private abbrev Pair := {P : Finset (ZMod n) // P.card = 2}
private abbrev Solution := {p : Pair n × ZMod n // 2 * ((∑ a ∈ p.1.val, a) + p.2) = 1}
private abbrev Marked := Σ S : UniformSupports n 2 3, S.val

private def sharedPair (p : Ordered42 n) : Solution n :=
  ⟨(⟨{p.val.1,p.val.2}, by simp [p.property.1]⟩, p.val.1), by
    simp only [sum_insert (notMem_singleton.mpr p.property.1), sum_singleton]
    linear_combination p.property.2⟩

private def distinctPair (m : Marked n) : Solution n :=
  ⟨(⟨m.1.val.erase m.2.val, by rw [card_erase_of_mem m.2.property, m.1.property.1]⟩, m.2.val), by
    rw [sum_erase_add _ _ m.2.property]
    exact m.1.property.2⟩

private theorem shared_mem (p : Ordered42 n) : (sharedPair n p).val.2 ∈ (sharedPair n p).val.1.val :=
  mem_insert_self _ _

private theorem distinct_not_mem (m : Marked n) : (distinctPair n m).val.2 ∉ (distinctPair n m).val.1.val :=
  notMem_erase _ _

private theorem sharedPair_inj : Function.Injective (sharedPair n) := by
  rintro ⟨⟨x,y⟩,h⟩ ⟨⟨u,v⟩,k⟩ he
  have hu : x = u := congrArg (fun s : Solution n => s.val.2) he
  subst u
  have hs : ({x,y} : Finset _) = {x,v} := congrArg (fun s : Solution n => s.val.1.val) he
  have hy : y ∈ ({x,v} : Finset _) := hs ▸ mem_insert_of_mem (mem_singleton_self _)
  exact Subtype.ext (Prod.ext rfl ((mem_insert.mp hy).resolve_left (Ne.symm h.1) |> mem_singleton.mp))

private theorem distinctPair_inj : Function.Injective (distinctPair n) := by
  rintro ⟨⟨S,hS⟩,⟨x,hx⟩⟩ ⟨⟨T,hT⟩,⟨y,hy⟩⟩ he
  have heq : x = y := congrArg (fun s : Solution n => s.val.2) he
  subst y
  have he' : S.erase x = T.erase x := congrArg (fun s : Solution n => s.val.1.val) he
  have hst : S = T := by simpa only [insert_erase hx, insert_erase hy] using congrArg (insert x) he'
  subst T
  rfl

private noncomputable def pairSplit : Ordered42 n ⊕ Marked n ≃ Solution n :=
  Equiv.ofBijective (Sum.elim (sharedPair n) (distinctPair n)) (by
    constructor
    · intro a b he
      cases a with
      | inl p =>
        cases b with
        | inl q => exact congrArg Sum.inl (sharedPair_inj n he)
        | inr q =>
          change sharedPair n p = distinctPair n q at he
          exact (distinct_not_mem n q (he ▸ shared_mem n p)).elim
      | inr p =>
        cases b with
        | inl q =>
          change distinctPair n p = sharedPair n q at he
          exact (distinct_not_mem n p (he.symm ▸ shared_mem n q)).elim
        | inr q => exact congrArg Sum.inr (distinctPair_inj n he)
    · rintro ⟨⟨⟨P,hP⟩,x⟩,hsol⟩
      change 2*((∑ a ∈ P,a)+x)=1 at hsol
      by_cases hx : x ∈ P
      · obtain ⟨y,hy⟩ := card_eq_one.mp (show (P.erase x).card = 1 by rw [card_erase_of_mem hx,hP])
        have hxy : x ≠ y := by
          intro he
          have hmem : x ∈ P.erase x := by rw [hy,he]; exact mem_singleton_self _
          exact notMem_erase _ _ hmem
        have hP' : P = {x,y} := by simpa only [insert_erase hx] using congrArg (insert x) hy
        subst P
        simp only [sum_insert (notMem_singleton.mpr hxy), sum_singleton] at hsol
        exact ⟨Sum.inl ⟨(x,y), hxy, by linear_combination hsol⟩, rfl⟩
      · have hc : (insert x P).card = 3 := by rw [card_insert_of_notMem hx,hP]
        have hcol : (2 : ZMod n)*(∑ a ∈ insert x P,a) = 1 := by
          rw [sum_insert hx, add_comm]; exact hsol
        refine ⟨Sum.inr ⟨⟨insert x P,hc,hcol⟩,⟨x,mem_insert_self _ _⟩⟩, Subtype.ext ?_⟩
        exact Prod.ext (Subtype.ext (erase_insert hx)) rfl)

variable [NeZero n]

private theorem card_solutions :
    Nat.card (Solution n) = if 2 ∣ n then 0 else n.choose 2 := by
  classical
  by_cases h : 2 ∣ n
  · have hn : ¬ (2 : ℕ).Coprime n := by
      simpa only [Nat.prime_two.coprime_iff_not_dvd, not_not] using h
    let : IsEmpty (Solution n) := ⟨fun s => hn (coprime_of_mul_eq_one n s.property)⟩
    simp [h]
  · obtain ⟨t,ht,hu⟩ := existsUnique_mul_eq_one n 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h)
    let e : Solution n ≃ Pair n :=
      { toFun := fun s => s.val.1
        invFun := fun P => ⟨(P,t - ∑ a ∈ P.val,a), by simpa using ht⟩
        left_inv := fun s => by
          apply Subtype.ext
          refine Prod.ext rfl ?_
          exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using (hu _ s.property).symm)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, ite_eq_right h, Nat.card_eq_fintype_card]
    simpa only [ZMod.card] using (Fintype.card_finset_len (α := ZMod n) 2)

/-- Mark an unordered pair in a colour-one 222 monomial. Repeated third
variables give precisely the 42 monomials instead. -/
theorem triple_pair_color_count :
    3 * Nat.card (UniformSupports n 2 3) + Nat.card (Ordered42 n) =
      if 2 ∣ n then 0 else n.choose 2 := by
  classical
  let : Fintype (UniformSupports n 2 3) := by unfold UniformSupports; infer_instance
  let : Fintype (Ordered42 n) := by unfold Ordered42; infer_instance
  have hm : Nat.card (Marked n) = 3 * Nat.card (UniformSupports n 2 3) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_coe, fun s : UniformSupports n 2 3 => s.property.1,
      sum_const, card_univ, nsmul_eq_mul, mul_comm, Nat.cast_id]
  rw [← hm, Nat.add_comm, ← Nat.card_sum, Nat.card_congr (pairSplit n), card_solutions]

#print axioms triple_pair_color_count
end KiwiLean.Audit2_3
