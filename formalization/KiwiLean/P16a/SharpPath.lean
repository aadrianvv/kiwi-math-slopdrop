module

public import KiwiLean.P16a.Chain
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Split a sequence of primes into consecutive paths with separate small endpoints. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset
open scoped Nat.Prime

variable {m l W n : ℕ}

namespace SharpPath

private def pack (e : Fin m × Fin 2 → ℕ) (q : Fin (m*l) → ℕ)
    (p : Fin m × Fin (l+2)) : ℕ :=
  if h : p.2.val = 0 then e (p.1, 0)
  else if h' : p.2.val = l+1 then e (p.1, 1)
  else q (finProdFinEquiv (p.1, (⟨p.2.val-1, by omega⟩ : Fin l)))

private lemma repr (e : Fin m × Fin 2 → ℕ) (q : Fin (m*l) → ℕ)
    (i : Fin m) (j : Fin (l+2)) :
    (j.val = 0 ∧ pack e q (i,j) = e (i,0)) ∨
    (j.val = l+1 ∧ pack e q (i,j) = e (i,1)) ∨
    ∃ k : Fin l, j.val = k.val + 1 ∧ pack e q (i,j) = q (finProdFinEquiv (i,k)) := by
  by_cases h : j.val = 0
  · exact .inl ⟨h, by simp [pack, h]⟩
  by_cases h' : j.val = l+1
  · exact .inr (.inl ⟨h', by simp [pack, h']⟩)
  exact .inr (.inr ⟨⟨j.val-1, by omega⟩, by simp; omega, by simp [pack, h, h']⟩)

private lemma pack_injective {e : Fin m × Fin 2 → ℕ} {q : Fin (m*l) → ℕ}
    (he : Function.Injective e) (hq : Function.Injective q) (hneq : ∀ x y, e x ≠ q y) :
    Function.Injective (pack e q) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ h
  have hneq' (x y) : q y ≠ e x := (hneq x y).symm
  rcases repr e q i j with ⟨hj,hj'⟩ | ⟨hj,hj'⟩ | ⟨k,hj,hj'⟩ <;>
    rcases repr e q u v with ⟨hv,hv'⟩ | ⟨hv,hv'⟩ | ⟨r,hv,hv'⟩ <;>
    rw [hj',hv'] at h
  all_goals
    simp only [he.eq_iff, hq.eq_iff, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, hneq, hneq'] at h
  all_goals
    simp only [Prod.mk.injEq, Fin.ext_iff]
    omega

end SharpPath

open SharpPath in
/-- Give each chain two small unused primes and a consecutive segment of the sequence q.
The construction also permits chains without interior primes. -/
theorem sharp_path {P : Finset ℕ} {q : Fin (m*l) → ℕ}
    (hP : P ⊆ Nat.primesLE W) (hcount : P.card + 2*m ≤ π W) (hw : W*W ≤ n)
    (hq : Function.Injective q)
    (hprime : ∀ i, (q i).Prime ∧ W < q i ∧ q i ≤ n)
    (hend : ∀ i, q i * W ≤ n)
    (hadj : ∀ i j : Fin (m*l), i.val+1 = j.val → q i * q j ≤ n) :
    ∃ b : Fin m × Fin (l+2) → ℕ, Function.Injective b ∧
      (∀ p, (b p).Prime ∧ b p ∉ P ∧ b p ≤ n) ∧
      (∀ i, b (i,0) ≤ W ∧ b (i,Fin.last (l+1)) ≤ W) ∧
      ∀ i (j : Fin (l+1)), b (i,j.castSucc) * b (i,j.succ) ≤ n := by
  let E := Nat.primesLE W \ P
  have hc : Fintype.card (Fin m × Fin 2) ≤ Fintype.card E := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    refine le_trans ?_ (Finset.le_card_sdiff _ _)
    rw [Nat.primesLE_card_eq_primeCounting]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let e (x : Fin m × Fin 2) := (f x).val
  have he : Function.Injective e := fun _ _ h => f.injective (Subtype.ext h)
  have he' (x) : (e x).Prime ∧ e x ∉ P ∧ e x ≤ W := by
    obtain ⟨hx,hp⟩ := mem_sdiff.mp (f x).property
    exact ⟨Nat.prime_of_mem_primesLE hx, hp, Nat.le_of_mem_primesLE hx⟩
  refine ⟨pack e q, pack_injective he hq (fun x y =>
    ((he' x).2.2.trans_lt (hprime y).2.1).ne), ?_, ?_, ?_⟩
  · have hsmall (x) : (e x).Prime ∧ e x ∉ P ∧ e x ≤ n :=
      ⟨(he' x).1, (he' x).2.1, (he' x).2.2.trans
        ((Nat.le_sqrt.mpr hw).trans (Nat.sqrt_le_self n))⟩
    have hlarge (x) : (q x).Prime ∧ q x ∉ P ∧ q x ≤ n :=
      ⟨(hprime x).1, fun h => (hprime x).2.1.not_ge (Nat.le_of_mem_primesLE (hP h)),
        (hprime x).2.2⟩
    rintro ⟨i,j⟩
    rcases repr e q i j with ⟨_,h⟩ | ⟨_,h⟩ | ⟨k,_,h⟩ <;> rw [h]
    · exact hsmall _
    · exact hsmall _
    · exact hlarge _
  · intro i
    simpa [pack] using And.intro (he' (i,0)).2.2 (he' (i,1)).2.2
  · intro i j
    rcases repr e q i j.castSucc with ⟨hj,hj'⟩ | ⟨hj,hj'⟩ | ⟨k,hj,hj'⟩ <;>
      rcases repr e q i j.succ with ⟨hv,hv'⟩ | ⟨hv,hv'⟩ | ⟨r,hv,hv'⟩ <;>
      rw [hj',hv']
    all_goals first
      | exact (Nat.mul_le_mul (he' _).2.2 (he' _).2.2).trans hw
      | exact (Nat.mul_le_mul_left _ (he' _).2.2).trans (hend _)
      | rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left _ (he' _).2.2).trans (hend _)
      | apply hadj
        simp only [finProdFinEquiv_apply_val]
        simp only [Fin.val_castSucc, Fin.val_succ] at hj hv
        omega

end KiwiLean.P16a
