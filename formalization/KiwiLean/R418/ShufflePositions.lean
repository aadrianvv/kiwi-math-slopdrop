import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-! The exact finite cost of splitting indexed positions into ordered
unlabelled blocks of equal size in the labelled shuffle (R418 §4). -/
namespace KiwiLean.R418

/-- An assignment of `kn` distinct locations to named blocks, induced by
some ordering of the locations. The orders within the fibers are forgotten. -/
def BlockShape (k n : ℕ) :=
  {p : Fin k × Fin n → Fin k // ∃ e : Equiv.Perm (Fin k × Fin n), ∀ z, (e z).1 = p z}

namespace BlockShape

variable {k n : ℕ}

noncomputable def orient (p : BlockShape k n) : Equiv.Perm (Fin k × Fin n) := p.property.choose
lemma orient_fst (p : BlockShape k n) (z : Fin k × Fin n) : (orient p z).1 = p.val z :=
  p.property.choose_spec z

private def inside (f : Fin k → Equiv.Perm (Fin n)) : Equiv.Perm (Fin k × Fin n) where
  toFun z := (z.1,f z.1 z.2)
  invFun z := (z.1,(f z.1).symm z.2)
  left_inv z := Prod.ext rfl ((f z.1).symm_apply_apply _)
  right_inv z := Prod.ext rfl ((f z.1).apply_symm_apply _)

/-- A permutation is uniquely its block shape and the `k` within-block
permutations relative to a fixed representative for that shape. -/
noncomputable def decomposition (k n : ℕ) :
  (BlockShape k n × (Fin k → Equiv.Perm (Fin n))) ≃ Equiv.Perm (Fin k × Fin n) := by
  let put (c : BlockShape k n × (Fin k → Equiv.Perm (Fin n))) := (orient c.1).trans (inside c.2)
  apply Equiv.ofBijective put
  constructor
  · rintro ⟨p,f⟩ ⟨q,h⟩ he
    have hp : p = q := by
      apply Subtype.ext; funext z
      have H := congrArg (fun (t : Equiv.Perm (Fin k × Fin n)) => (t z).1) he
      exact (orient_fst p z).symm.trans (H.trans (orient_fst q z))
    subst q
    have hf : f = h := by
      funext i; apply Equiv.ext; intro j
      have H := congrArg (fun (t : Equiv.Perm (Fin k × Fin n)) => (t ((orient p).symm (i,j))).2) he
      change f _ _ = h _ _ at H
      simpa only [Equiv.apply_symm_apply] using H
    rw [hf]
  · intro e
    let p : BlockShape k n := ⟨fun z => (e z).1, e,fun _ => rfl⟩
    let r := orient p
    have hr (z : Fin k × Fin n) : (r z).1 = (e z).1 := orient_fst p z
    let d (i : Fin k) (j : Fin n) := (e (r.symm (i,j))).2
    have hfirst (i : Fin k) (j : Fin n) : (e (r.symm (i,j))).1 = i := by
      rw [← hr,r.apply_symm_apply]
    have hinj (i : Fin k) : Function.Injective (d i) := by
      intro j l heq
      have hs : e (r.symm (i,j)) = e (r.symm (i,l)) :=
        Prod.ext ((hfirst i j).trans (hfirst i l).symm) heq
      exact congrArg Prod.snd (r.symm.injective (e.injective hs))
    let f (i : Fin k) := Equiv.ofBijective (d i) (hinj i).bijective_of_finite
    refine ⟨(p,f),?_⟩
    apply Equiv.ext; intro z
    refine Prod.ext (hr z) ?_
    change (e (r.symm ((r z).1,(r z).2))).2 = (e z).2
    simp

/-- Exact, division-free multinomial identity, valid also for zero size. -/
theorem card_mul_factorials (k n : ℕ) :
    Nat.card (BlockShape k n) * n.factorial^k = (k*n).factorial := by
  classical
  have h := Nat.card_congr (decomposition k n)
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)),
    Nat.card_eq_fintype_card (α := Equiv.Perm (Fin k × Fin n)),Fintype.card_perm,Fintype.card_perm,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h

end BlockShape
end KiwiLean.R418
