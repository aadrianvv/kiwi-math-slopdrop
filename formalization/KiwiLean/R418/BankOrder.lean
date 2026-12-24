import KiwiLean.R418.BankCut
import KiwiLean.R418.OrderMarker

/-! Read the actual markers in the common two-bank target in index order.
This is the finite order-test gluing in §4, with no globally definable
binary order on the domain. -/
namespace KiwiLean.R418

open Finset
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

private def selector {n h k : ℕ} (u : Fin n) (hl : u.val ≤ h) (hr : n-(u.val+1) ≤ h) (hk : 0 < k) :
    Fin (n+1) ↪o Fin (bankSize h k) := by
  let f (z : Fin (n+1)) : Fin (bankSize h k) := ⟨if z.val ≤ u.val+1 then h-u.val+z.val
    else h+(k+1)+(z.val-(u.val+2)),by split <;> change _ < h+(k+1)+h <;> omega⟩
  apply OrderEmbedding.ofStrictMono f
  intro i j hij; change (f i).val < (f j).val
  dsimp [f]; split_ifs <;> omega

/-- Fixing the actual pad set forces every induced map of two target
markers to respect the index order; the two chosen middle placeholders
come from the marker bank, while all required outside test entries lie in
the fixed extreme pads. -/
theorem bank_marker_order (I : ι ↪ α) (J : Set ι) {h k n : ℕ} (hk : 0 < k) (u : Fin n)
    (witness : ∀ p q : Fin (n+1) ↪o ι, (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
      ¬MatchOrbit G ∅ (I ∘ p) ((I ∘ q) ∘ Equiv.swap u.castSucc u.succ))
    (hl : u.val ≤ h) (hr : n-(u.val+1) ≤ h)
    (a b : Fin (bankSize h k) ↪o ι) (sep : ∀ i j, a i < b j) (ha : ∀ j, a j ∈ J) (hb : ∀ j, b j ∈ J)
    (g : Equiv.Perm α) (hg : g ∈ G) (fix : ∀ x ∈ bankPadSet a b, g (I x) = I x)
    {i j i' j' : Fin (k+1)} (hm : g (I (a (bankMark h k i))) = I (a (bankMark h k i')))
    (hm' : g (I (a (bankMark h k j))) = I (a (bankMark h k j'))) (hij : i < j) : i' < j' := by
  have uc : u.castSucc.val = u.val := rfl
  have us : u.succ.val = u.val+1 := rfl
  let s := selector u hl hr hk
  let frame := bankList a b sep (h+(k+1))
  let p := s.trans frame
  let m := (OrderEmbedding.ofStrictMono (bankMark h k) (fun i j Hij => by change h+i.val < h+j.val; omega)).trans a
  have pval (z : Fin (n+1)) : p z = if (s z).val < h+(k+1) then a (s z) else b (s z) := rfl
  have sv (z : Fin (n+1)) : (s z).val = if z.val ≤ u.val+1 then h-u.val+z.val
      else h+(k+1)+(z.val-(u.val+2)) := rfl
  have left (z) (hz : z < u.castSucc) : ∃ t : Fin h, p z = a (bankLeft h k t) := by
    have H : (s z).val < h := by rw [sv,ite_eq_left (by omega)]; omega
    refine ⟨⟨_,H⟩,?_⟩; rw [pval,ite_eq_left (by omega)]; rfl
  have right (z) (hz : u.succ < z) : ∃ t : Fin h, p z = b (bankRight h k t) := by
    have H := sv z; rw [ite_eq_right (by omega)] at H
    let t : Fin h := ⟨z.val-(u.val+2),by omega⟩
    refine ⟨t,?_⟩; rw [pval,ite_eq_right (by omega)]
    exact congrArg b (Fin.ext H)
  apply order_on_markers I J u witness p m _ (fun z => ha _) _ _ g hg _ hm hm' hij
  · intro z; rw [pval]; split <;> first | exact ha _ | exact hb _
  · intro t ht z; obtain ⟨q,hq⟩ := left t ht; rw [hq]
    apply a.strictMono; change q.val < h+z.val; omega
  · intro t ht z; obtain ⟨q,hq⟩ := right t ht; rw [hq]; exact sep _ _
  · intro t ht ht'
    by_cases H : t < u.castSucc
    · obtain ⟨q,hq⟩ := left t H; rw [hq]; apply fix
      exact mem_union_left _ (mem_map_of_mem _ (mem_univ q))
    · have H' : u.succ < t := by omega
      obtain ⟨q,hq⟩ := right t H'; rw [hq]; apply fix
      exact mem_union_right _ (mem_map_of_mem _ (mem_univ q))

end KiwiLean.R418
