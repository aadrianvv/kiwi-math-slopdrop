import KiwiLean.R412.AdaptiveCoins
import Mathlib.Data.Fin.Tuple.Basic

/-!
# R412: the exact finite-product failure bound for adaptive transitions

A successful computation maintains the specified prefix invariant.
The bound adds one conditional failure probability per stage, not one
per possible transcript. This applies also to an early stopping state,
which can be made absorbing.
-/

set_option autoImplicit false
namespace KiwiLean.R412.PrivateGrid

variable {α β S : Type*}

theorem prob_equiv [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    prob (fun x => P (e x)) = prob P := by
  classical
  rw [prob_indicator,prob_indicator,Fintype.card_congr e]
  exact congrArg (fun z : ℝ => z/Fintype.card β)
    (e.sum_comp fun y => if P y then (1:ℝ) else 0)

def evolve (f : S → ℕ → α → Option S) (s : S) : (n : ℕ) → (Fin n → α) → Option S
  | 0, _ => some s
  | n+1, w => (evolve f s n (fun i => w i.succ)).bind (fun a => f a n (w 0))

variable {f : S → ℕ → α → Option S} {s : S} {N : ℕ} {R : S → ℕ → Prop}

theorem evolve_spec (hs : R s 0)
    (hf : ∀ a j, j < N → R a j → ∀ u b, f a j u = some b → R b (j+1))
    {n : ℕ} (hn : n ≤ N) {w : Fin n → α} {b : S}
    (he : evolve f s n w = some b) : R b n := by
  induction n generalizing b with
  | zero =>
    obtain rfl := Option.some.inj he
    exact hs
  | succ n ih =>
    rw [evolve] at he
    obtain ⟨a,ha,hb⟩ := Option.bind_eq_some_iff.mp he
    exact hf a n hn (ih (by omega) ha) (w 0) b hb

variable [Fintype α] [Nonempty α] {p : ℝ}

theorem evolve_failure (hs : R s 0)
    (hf : ∀ a j, j < N → R a j → ∀ u b, f a j u = some b → R b (j+1))
    (hp : 0 ≤ p) (hr : ∀ a j, j < N → R a j → prob (fun u => f a j u = none) ≤ p)
    {n : ℕ} (hn : n ≤ N) :
    prob (fun w : Fin n → α => evolve f s n w = none) ≤ (n:ℝ)*p := by
  induction n with
  | zero => simp [prob,mass,evolve]
  | succ n ih =>
    let e : (Fin n → α) × α ≃ (Fin (n+1) → α) :=
      (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => α)
    let P (w : Fin n → α) := evolve f s n w = none
    let F (z : (Fin n → α) × α) := evolve f s (n+1) (e z) = none
    have hc (w) (hw : ¬P w) : prob (fun u => F (w,u)) ≤ p := by
      obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hw
      have hh := hr a n hn (evolve_spec hs hf (by omega) ha)
      have he (u) : F (w,u) ↔ f a n u = none := by
        change evolve f s (n+1) (Fin.cons u w) = none ↔ _
        simp [evolve,ha]
      simp_rw [he]
      exact hh
    rw [← prob_equiv e,Nat.cast_succ,add_mul,one_mul]
    exact (prob_bind P F hp hc).trans (add_le_add_left (ih (by omega)) _)

#print axioms evolve_spec
#print axioms evolve_failure
end KiwiLean.R412.PrivateGrid
