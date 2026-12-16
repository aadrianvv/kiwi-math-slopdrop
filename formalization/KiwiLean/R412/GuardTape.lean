import KiwiLean.R412.AdaptiveTape

/-!
# R412: the guarded, three-way outcome of a finite adaptive tape

Outer none means repeat the random tape. Some none means discard
the candidate and never attempt any of its later stages. Two somes
mean that the next stage can run. Nothing about the correctness of
the geometric guess enters the bound on repeat probability.
-/

set_option autoImplicit false
namespace KiwiLean.R412.PrivateGrid

abbrev Guarded (S : Type*) := Option (Option S)

namespace Guarded

variable {S A : Type*}

def next (f : S → ℕ → A → Guarded S) (s : Option S) (n : ℕ) (u : A) :=
  match s with
  | none => some none
  | some t => f t n u

def fold (f : S → ℕ → A → Guarded S) (s : S) (n : ℕ) (w : Fin n → A) : Guarded S :=
  evolve (next f) (some s) n w

variable {g : S → ℕ → A → Option S} {f : S → ℕ → A → Guarded S} {s : S}
    {N : ℕ} {R : S → ℕ → Prop}

theorem agrees (hs : R s 0)
    (hg : ∀ a j, j < N → R a j → ∀ u b, g a j u = some b → R b (j+1))
    (hf : ∀ a j, j < N → R a j → ∀ u, f a j u = (g a j u).map some)
    {n : ℕ} (hn : n ≤ N) (w : Fin n → A) :
    fold f s n w = (evolve g s n w).map some := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (by omega) (fun i => w i.succ)
    unfold fold at hh ⊢
    simp only [evolve,hh]
    cases he : evolve g s n (fun i => w i.succ) with
    | none => rfl
    | some a => exact hf a n hn (evolve_spec hs hg (by omega) he) _

theorem failure [Fintype A] [Nonempty A] {p : ℝ} (hp : 0 ≤ p)
    (hf : ∀ a j, j < N → prob (fun u => f a j u = none) ≤ p) :
    prob (fun w : Fin N → A => fold f s N w = none) ≤ N*p := by
  refine evolve_failure (f := next f) (R := fun _ _ => True) (N := N) (s := some s)
    trivial (by intros; trivial) hp ?_ le_rfl
  rintro (_|a) j hj _
  · simpa [next,prob,mass] using hp
  exact hf a j hj

#print axioms agrees
#print axioms failure
end Guarded
end KiwiLean.R412.PrivateGrid
