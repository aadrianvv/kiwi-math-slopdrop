import KiwiLean.R418.ExteriorRamsey
import Mathlib.GroupTheory.Perm.Sign

/-! R418 §3, the order test in the actual permutation action. Non-total
indiscernibility gives an *adjacent* interchange forbidden on every
pair of increasing lists, with the same witness arity and positions. -/
namespace KiwiLean.R418

variable {α ι β γ : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

lemma MatchOrbit.precomp {D : Finset α} {x y : γ → α} (h : MatchOrbit G D x y) (f : β → γ) :
    MatchOrbit G D (x ∘ f) (y ∘ f) := by
  obtain ⟨g,hg,hD,hm⟩ := h
  exact ⟨g,hg,hD,fun j => hm (f j)⟩

/-- The permutations of positions on a single tuple that one can actually
realize by an element of the indicated pointwise stabilizer. -/
def realizedPermutations (G : Subgroup (Equiv.Perm α)) (D : Finset α) (x : γ → α) :
    Submonoid (Equiv.Perm γ) where
  carrier := {σ | MatchOrbit G D x (x ∘ σ)}
  one_mem' := MatchOrbit.refl G D x
  mul_mem' {_σ τ} hσ hτ := hτ.trans (hσ.precomp (τ : γ → γ))

/-- If one finite in-sequence list cannot be freely reordered, there are
fixed adjacent ranks which *no* two increasing lists can be matched
across with those two ranks reversed, at this same arity. -/
theorem robust_order_witness (I : ι → α) (J : Set ι) (D : Finset α)
    (ind : OrbitIndiscernibleOn G I J D)
    (ntot : ∃ (n : ℕ) (w : Fin n ↪o ι), (∀ j, w j ∈ J) ∧
      ∃ σ : Equiv.Perm (Fin n), ¬ MatchOrbit G D (I ∘ w) ((I ∘ w) ∘ σ)) :
    ∃ (n : ℕ) (i : Fin n), ∀ p q : Fin (n+1) ↪o ι, (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
      ¬MatchOrbit G D (I ∘ p) ((I ∘ q) ∘ Equiv.swap i.castSucc i.succ) := by
  classical
  obtain ⟨n,w,hw,σ,hσ⟩ := ntot
  cases n with
  | zero =>
    exfalso; apply hσ
    exact ⟨1,G.one_mem,by simp,fun j => Fin.elim0 j⟩
  | succ n =>
    let P := realizedPermutations G D (I ∘ w)
    have missing : ∃ i : Fin n, Equiv.swap i.castSucc i.succ ∉ P := by
      by_contra! h
      have hs : Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) ≤ P :=
        Submonoid.closure_le.mpr (fun z hz => by obtain ⟨i,rfl⟩ := hz; exact h i)
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hs
      exact hσ (hs (show σ ∈ (⊤ : Submonoid (Equiv.Perm (Fin (n+1)))) from trivial))
    obtain ⟨i,hi⟩ := missing
    refine ⟨n,i,?_⟩
    intro p q hp hq hbad
    exact hi ((ind _ w p hw hp).trans (hbad.trans ((ind _ q w hq hw).precomp _)))

end KiwiLean.R418
