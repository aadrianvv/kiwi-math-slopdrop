import KiwiLean.P25a.GrowthFromPatches

/-! R407, PATCHES §2. Adjacent-rank orbit tests allow arbitrary padding
before and after the tested pair. We will use both a swap and a crossing
as obstructions. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I : ℚ ↪ α} {n : ℕ}

def Test (G : GroupOn α) (I : ℚ ↪ α) (n : ℕ) :=
  ∀ (p q : Fin (n+1) ↪o ℚ) (x y u v : ℚ), x < y → u < v →
    (∀ i, p i < x) → (∀ i, p i < u) → (∀ i, y < q i) → (∀ i, v < q i) →
    ∀ g : G, (∀ i, g.val (I (p i)) = I (p i)) → (∀ i, g.val (I (q i)) = I (q i)) →
      g.val (I x) = I v → g.val (I y) ≠ I u

private def pairs (p q : Fin (n+1) ↪o ℚ) (x y : ℚ) (xy : x < y)
    (lo : ∀ i, p i < x) (hi : ∀ i, y < q i) (a : Fin n) : Fin (n+1) ↪o ℚ := by
  let f (z : Fin (n+1)) :=
    if z < a.castSucc then p z else if z = a.castSucc then x else if z = a.succ then y else q z
  apply OrderEmbedding.ofStrictMono f
  intro i j ij
  have eq : a.castSucc.val + 1 = a.succ.val := rfl
  have t := p.strictMono ij
  have s := q.strictMono ij
  have l := lo i
  have r := hi j
  simp only [f]
  split_ifs <;> first | assumption | exact l.trans xy | exact xy.trans r |
    exact (l.trans xy).trans r | omega

theorem test_of_witness {a : Fin n}
    (test : ∀ p q : Fin (n+1) ↪o ℚ,
      ¬MatchOrbit G ∅ (I ∘ p) ((I ∘ q) ∘ Equiv.swap a.castSucc a.succ)) : Test G I n := by
  intro p q x y u v xy uv px pu yq vq g gp gq gx gy
  apply test (pairs p q x y xy px yq a) (pairs p q u v uv pu vq a)
  refine ⟨g,g.property,by simp,?_⟩
  intro i
  change g.val (I (pairs _ _ _ _ _ _ _ _ i)) = I (pairs _ _ _ _ _ _ _ _ (Equiv.swap _ _ i))
  have eq : a.castSucc.val + 1 = a.succ.val := rfl
  have pp (j : Fin (n+1)) : pairs p q x y xy px yq a j =
      (if j < a.castSucc then p j else if j = a.castSucc then x else if j = a.succ then y else q j) := rfl
  have qq (j : Fin (n+1)) : pairs p q u v uv pu vq a j =
      (if j < a.castSucc then p j else if j = a.castSucc then u else if j = a.succ then v else q j) := rfl
  have ne : a.castSucc ≠ a.succ := by omega
  by_cases hx : i = a.castSucc
  · subst i
    rw [Equiv.swap_apply_left]
    simpa [pp,qq,ne.symm,show ¬a.succ < a.castSucc by omega] using gx
  by_cases hy : i = a.succ
  · subst i
    rw [Equiv.swap_apply_right]
    simpa [pp,qq,hx,show ¬a.succ < a.castSucc by omega] using gy
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  by_cases h : i < a.castSucc
  · simpa [pp,qq,h] using gp i
  · simpa [pp,qq,h,hx,hy] using gq i

theorem Carrier.test (seq : Carrier G I) : ∃ n, Test G I n := by
  obtain ⟨n,w,σ,bad⟩ := seq.2
  obtain ⟨k,a,test⟩ := robust_order_witness I Set.univ ∅ seq.1
    ⟨n,w,fun _ => Set.mem_univ _,σ,bad⟩
  exact ⟨k,test_of_witness (a := a) (fun p q => test p q (fun _ => Set.mem_univ _)
    (fun _ => Set.mem_univ _))⟩

theorem Test.mono {m : ℕ} (h : Test G I n) (le : n ≤ m) : Test G I m := by
  let e := Fin.castLEOrderEmb (Nat.succ_le_succ le)
  exact fun p q x y u v xy uv px pu yq vq g gp gq =>
    h (e.trans p) (e.trans q) x y u v xy uv
      (fun i => px (e i)) (fun i => pu (e i)) (fun i => yq (e i)) (fun i => vq (e i)) g
      (fun i => gp (e i)) (fun i => gq (e i))

#print axioms Carrier.test
end KiwiLean.P25a
