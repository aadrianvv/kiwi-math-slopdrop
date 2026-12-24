import KiwiLean.R399.Translinear
import KiwiLean.R399.HigherTypes

/-!
# R399 §2: first-order tests for the iterated labels

The first mark is A. Equality of higher types is a fixed formula for each
depth, since a quantified vertex serves as a name for each nonempty
part. Empty labels have both attachment bits true for every vertex.
The three remaining marks will select proxies in the next transduction.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399.MarkedFO

variable {V B : Type*} {n : ℕ}

def fullTest (same : Fin (n+1) → Fin (n+1) → MarkedFO 4 (n+1)) (x z : Fin n) :
    MarkedFO 4 n :=
  all (impl (same 0 z.succ) (impl (neg (equal 0 x.succ)) (edge x.succ 0)))

def antiTest (same : Fin (n+1) → Fin (n+1) → MarkedFO 4 (n+1)) (x z : Fin n) :
    MarkedFO 4 n :=
  all (impl (same 0 z.succ) (impl (neg (equal 0 x.succ)) (neg (edge x.succ 0))))

/-- Two variables have equal Tⱼ₊₁ labels (Lean uses zero-based depth). -/
def sameType : ℕ → {n : ℕ} → Fin n → Fin n → MarkedFO 4 n
  | 0, _, x, y => disj (equal x y) (conj (neg (mark 0 x)) (conj (neg (mark 0 y))
      (all (impl (mark 0 0) (equiv (edge x.succ 0) (edge y.succ 0))))))
  | j+1, _, x, y => conj (sameType j x y) (all (conj
      (equiv (fullTest (sameType j) x.succ 0) (fullTest (sameType j) y.succ 0))
      (equiv (antiTest (sameType j) x.succ 0) (antiTest (sameType j) y.succ 0))))

private theorem open_test (row : V → V → Prop) (A : Finset V) (x y : V) :
    (x = y ∨ x ∉ A ∧ y ∉ A ∧ ∀ z ∈ A, (row x z ↔ row y z)) ↔
      openType row A x = openType row A y := by
  constructor
  · rintro (rfl|⟨hx,hy,h⟩)
    · rfl
    have he := (agree_iff_trace row).mp (show Agree row A x y from fun z hz => propext (h z hz))
    simp [openType,hx,hy,he]
  · intro h
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact Or.inl (by simpa [openType,hx,hy] using h)
    · simp [openType,hx,hy] at h
    · simp [openType,hx,hy] at h
    · exact Or.inr ⟨hx,hy,fun z hz => (agree_of_openType h z hz).to_iff⟩

private theorem all_tests (row : V → V → Prop) (P : V → B) (x y : V) :
    (P x = P y ∧ ∀ z,
      ((∀ w, P w = P z → w ≠ x → row x w) ↔ (∀ w, P w = P z → w ≠ y → row y w)) ∧
      ((∀ w, P w = P z → w ≠ x → ¬ row x w) ↔ (∀ w, P w = P z → w ≠ y → ¬ row y w))) ↔
      (P x, fun b => (completeTo row P x b, anticompleteTo row P x b)) =
      (P y, fun b => (completeTo row P y b, anticompleteTo row P y b)) := by
  constructor
  · rintro ⟨he,h⟩
    refine Prod.ext he ?_
    funext b
    change (completeTo row P x b, anticompleteTo row P x b) = _
    by_cases hb : ∃ z, P z = b
    · obtain ⟨z,rfl⟩ := hb
      simpa only [Prod.mk.injEq,completeTo,anticompleteTo,decide_eq_decide] using h z
    · have h' (z : V) : P z ≠ b := fun he => hb ⟨z,he⟩
      simp [completeTo,anticompleteTo,h']
  · intro h
    refine ⟨congrArg Prod.fst h,?_⟩
    intro z
    have h' := congrFun (congrArg Prod.snd h) (P z)
    simpa only [Prod.mk.injEq,completeTo,anticompleteTo,decide_eq_decide] using h'

theorem realize_sameType (G : SimpleGraph V) (M : Fin 4 → Finset V) (j : ℕ)
    (e : Fin n → V) (x y : Fin n) :
    realize G M e (sameType j x y) ↔
      higherType G.Adj (M 0) j (e x) = higherType G.Adj (M 0) j (e y) := by
  induction j generalizing n with
  | zero =>
    simp only [sameType,realize,Fin.cons_zero,Fin.cons_succ,higherType]
    exact open_test _ _ _ _
  | succ j ih =>
    rw [sameType]
    simp only [realize,fullTest,antiTest,ih,Fin.cons_zero,Fin.cons_succ]
    exact all_tests G.Adj (higherType G.Adj (M 0) j) (e x) (e y)

theorem realize_fullTest (G : SimpleGraph V) (M : Fin 4 → Finset V) (j : ℕ)
    (e : Fin n → V) (x z : Fin n) :
    realize G M e (fullTest (sameType j) x z) ↔
      completeTo G.Adj (higherType G.Adj (M 0) j) (e x) (higherType G.Adj (M 0) j (e z)) = true := by
  simp only [realize,fullTest,realize_sameType,Fin.cons_zero,Fin.cons_succ,
    completeTo,decide_eq_true_eq]

theorem realize_antiTest (G : SimpleGraph V) (M : Fin 4 → Finset V) (j : ℕ)
    (e : Fin n → V) (x z : Fin n) :
    realize G M e (antiTest (sameType j) x z) ↔
      anticompleteTo G.Adj (higherType G.Adj (M 0) j) (e x) (higherType G.Adj (M 0) j (e z)) = true := by
  simp only [realize,antiTest,realize_sameType,Fin.cons_zero,Fin.cons_succ,
    anticompleteTo,decide_eq_true_eq]

end KiwiLean.R399.MarkedFO
