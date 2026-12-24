import KiwiLean.R399.OpenTypePrediction

/-! R399 §2: the actual iterated attachment partition labels. A vertex
is labeled by its previous type and two bits on every previous type:
complete or anticomplete after deleting the vertex itself. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V : Type*}

def TypeLabel (V : Type*) : ℕ → Type _
  | 0 => V ⊕ Finset V
  | j+1 => TypeLabel V j × (TypeLabel V j → Bool × Bool)

noncomputable def completeTo (row : V → V → Prop) {B : Type*}
    (label : V → B) (v : V) (b : B) : Bool :=
  decide (∀ w, label w = b → w ≠ v → row v w)

noncomputable def anticompleteTo (row : V → V → Prop) {B : Type*}
    (label : V → B) (v : V) (b : B) : Bool :=
  decide (∀ w, label w = b → w ≠ v → ¬ row v w)

noncomputable def higherType (row : V → V → Prop) (A : Finset V) :
    (j : ℕ) → V → TypeLabel V j
  | 0, v => openType row A v
  | j+1, v => (higherType row A j v, fun b =>
      (completeTo row (higherType row A j) v b,
       anticompleteTo row (higherType row A j) v b))

theorem higherType_pred {row : V → V → Prop} {A : Finset V} {j : ℕ} {u v : V}
    (h : higherType row A (j+1) u = higherType row A (j+1) v) :
    higherType row A j u = higherType row A j v :=
  congrArg Prod.fst h

theorem higherType_agree {row : V → V → Prop} {A : Finset V}
    {j : ℕ} {u v : V} (h : higherType row A j u = higherType row A j v) :
    Agree row A u v := by
  induction j with
  | zero => exact agree_of_openType h
  | succ j ih => exact ih (higherType_pred h)

theorem higherType_refines {row : V → V → Prop} {A B : Finset V} (hAB : A ⊆ B)
    (j : ℕ) {u v : V} (h : higherType row B j u = higherType row B j v) :
    higherType row A j u = higherType row A j v := by
  classical
  induction j generalizing u v with
  | zero => exact openType_refines hAB h
  | succ j ih =>
    let P := higherType row A j
    let Q := higherType row B j
    change (P u, fun a => (completeTo row P u a, anticompleteTo row P u a)) =
      (P v, fun a => (completeTo row P v a, anticompleteTo row P v a))
    have same := congrArg Prod.snd h
    have complete (b : TypeLabel V j) :
        completeTo row Q u b = completeTo row Q v b :=
      congrArg Prod.fst (congrFun same b)
    have anti (b : TypeLabel V j) :
        anticompleteTo row Q u b = anticompleteTo row Q v b :=
      congrArg Prod.snd (congrFun same b)
    refine Prod.ext (ih (higherType_pred h)) ?_
    funext a
    have transport (p : V → V → Prop) (e : ∀ b,
        (∀ w, Q w = b → w ≠ u → p u w) ↔ (∀ w, Q w = b → w ≠ v → p v w)) :
        (∀ w, P w = a → w ≠ u → p u w) ↔ (∀ w, P w = a → w ≠ v → p v w) := by
      constructor
      · intro all w hw hne
        refine (e (Q w)).mp (fun z hz hzu => all z ((ih hz).trans hw) hzu) w rfl hne
      · intro all w hw hne
        refine (e (Q w)).mpr (fun z hz hzv => all z ((ih hz).trans hw) hzv) w rfl hne
    refine Prod.ext ?_ ?_
    · simp only [completeTo,decide_eq_decide]
      exact transport row (fun b => by simpa only [completeTo,decide_eq_decide] using complete b)
    · simp only [anticompleteTo,decide_eq_decide]
      exact transport (fun x y => ¬ row x y)
        (fun b => by simpa only [anticompleteTo,decide_eq_decide] using anti b)

#print axioms higherType_refines
#print axioms higherType_agree

end KiwiLean.R399
