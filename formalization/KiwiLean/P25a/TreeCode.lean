import KiwiLean.P25a.SupportedGluing

/-! A finite alphabet and a linear budget for the description trees in R407 §8.
Empty sides get one leaf. This removes any need for extra branching flags. -/

namespace KiwiLean.P25a

set_option autoImplicit false

inductive Tree (L I : Type*)
| leaf : L → Tree L I
| fork : I → Tree L I → Tree L I → Tree L I

namespace Tree
variable {L I : Type*}

def word : Tree L I → List (L ⊕ I)
  | leaf l => [Sum.inl l]
  | fork i s t => Sum.inr i :: (word s ++ word t)

theorem prefix_unique {x y : Tree L I} {s t : List (L ⊕ I)}
    (e : word x ++ s = word y ++ t) : x = y ∧ s = t := by
  induction x generalizing y s t with
  | leaf l =>
    cases y with
    | leaf m => simpa [word] using e
    | fork => simp [word] at e
  | fork i a b ha hb =>
    cases y with
    | leaf => simp [word] at e
    | fork j c d =>
      simp only [word,List.cons_append,List.cons.injEq,Sum.inr.injEq,List.append_assoc] at e
      obtain ⟨rfl,h⟩ := e
      obtain ⟨rfl,h'⟩ := ha h
      obtain ⟨rfl,rfl⟩ := hb h'
      exact ⟨rfl,rfl⟩

theorem word_injective : Function.Injective (word (L := L) (I := I)) := by
  intro x y he
  exact (prefix_unique (s := []) (t := []) (x := x) (y := y) (by rw [he])).1

theorem cardinality [Finite L] [Finite I] {τ : Type*} {n : ℕ} (f : τ → Tree L I)
    (inj : Function.Injective f) (small : ∀ a, (word (f a)).length ≤ n) :
    Nat.card τ ≤ Nat.card (Option (L ⊕ I)) ^ n := by
  let code (a : τ) (i : Fin n) := (word (f a))[i.val]?
  have h : Function.Injective code := by
    intro x y e
    apply inj
    apply word_injective
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun e ⟨i,hi⟩
    · rw [List.getElem?_eq_none ((small x).trans (le_of_not_gt hi)),
        List.getElem?_eq_none ((small y).trans (le_of_not_gt hi))]
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective code h

end Tree

/-- Each nonempty unary step decreases the guard, paying for the new
vertex and its empty sibling. A two-sided split can reset both guards. -/
def budget (k n f : ℕ) := if n = 0 then 1 else (n-1)*(4*k+4) + 2*f + 1

theorem budget_pos (k n f : ℕ) : 1 ≤ budget k n f := by
  unfold budget
  split <;> omega

theorem budget_split {k f e d m n : ℕ} (he : e ≤ k) (hd : d ≤ k) (pos : 0 < m + n)
    (left : n = 0 → e < f) (right : m = 0 → d < f) :
    1 + budget k m e + budget k n d ≤ budget k (m+n) f := by
  by_cases hm : m = 0
  · have := right hm
    simp only [hm,zero_add] at pos ⊢
    simp only [budget, ↓reduceIte,pos.ne']
    omega
  by_cases hn : n = 0
  · have := left hn
    simp only [hn,add_zero] at pos ⊢
    simp only [budget, ↓reduceIte,pos.ne']
    omega
  have eq : m+n-1 = (m-1)+(n-1)+1 := by omega
  simp only [budget,↓reduceIte,hm,hn,pos.ne',eq,add_mul,one_mul]
  omega

theorem budget_linear {k n f : ℕ} (hf : f ≤ k) (hn : 0 < n) :
    budget k n f ≤ (4*k+4)*n := by
  simp only [budget,hn.ne',↓reduceIte,mul_comm (n-1) (4*k+4)]
  have he : (4*k+4)*n = (4*k+4)*(n-1)+(4*k+4) := by
    rw [← Nat.mul_succ (4*k+4) (n-1),Nat.succ_eq_add_one,Nat.sub_add_cancel hn]
  omega

#print axioms Tree.cardinality
#print axioms budget_split
end KiwiLean.P25a
