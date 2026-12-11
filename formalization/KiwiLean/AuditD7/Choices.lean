import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

namespace KiwiLean.AuditD7

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {β : ι → Type*} [∀ i, DecidableEq (β i)]

def ChoiceSet (C : Finset (Sigma β)) : Prop :=
  ∀ c ∈ C, ∀ d ∈ C, c.1 = d.1 → c = d

def pack (f : ∀ i, Option (β i)) : Finset (Sigma β) :=
  Finset.univ.biUnion (fun i => (f i).elim ∅ (fun x => {⟨i,x⟩}))

theorem mem_pack (f : ∀ i, Option (β i)) (i : ι) (x : β i) :
    Sigma.mk i x ∈ pack f ↔ f i = some x := by
  simp only [pack, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j,hj⟩
    cases hh : f j with
    | none => simp [hh] at hj
    | some y =>
      have he : Sigma.mk i x = Sigma.mk j y := by simpa [hh] using hj
      cases he
      exact hh
  · intro h
    exact ⟨i, by simp [h]⟩

theorem pack_choice (f : ∀ i, Option (β i)) : ChoiceSet (pack f) := by
  rintro ⟨i,x⟩ hx ⟨j,y⟩ hy h
  change i = j at h
  subst j
  have he := ((mem_pack f i x).1 hx).symm.trans ((mem_pack f i y).1 hy)
  exact congrArg (Sigma.mk i) (Option.some.inj he)

theorem pack_injective : Function.Injective (pack (β := β)) := by
  intro f g h
  funext i
  cases hf : f i with
  | none =>
    cases hg : g i with
    | none => rfl
    | some x =>
      have hm := (mem_pack g i x).2 hg
      rw [← h] at hm
      have hh := (mem_pack f i x).1 hm
      rw [hf] at hh
      cases hh
  | some x =>
    have hm := (mem_pack f i x).2 hf
    rw [h] at hm
    exact ((mem_pack g i x).1 hm).symm

theorem pack_surj (C : Finset (Sigma β)) (hc : ChoiceSet C) :
    ∃ f : ∀ i, Option (β i), pack f = C := by
  classical
  let f (i : ι) : Option (β i) :=
    if h : ∃ x : β i, Sigma.mk i x ∈ C then some (Classical.choose h) else none
  refine ⟨f, ?_⟩
  ext c
  obtain ⟨i,x⟩ := c
  rw [mem_pack]
  unfold f
  split
  · rename_i h
    have hm := Classical.choose_spec h
    constructor
    · intro he
      exact Option.some.inj he ▸ hm
    · intro hx
      exact congrArg some (eq_of_heq (Sigma.mk.inj_iff.mp (hc _ hm _ hx rfl)).2)
  · rename_i h
    constructor
    · intro he
      cases he
    · intro hx
      exact (h ⟨x,hx⟩).elim

noncomputable def choiceEquiv :
    (∀ i, Option (β i)) ≃ {C : Finset (Sigma β) // ChoiceSet C} :=
  Equiv.ofBijective (fun f => ⟨pack f, pack_choice f⟩)
    ⟨fun _ _ h => pack_injective (congrArg Subtype.val h), by
      intro C
      obtain ⟨f,h⟩ := pack_surj C.val C.property
      exact ⟨f, Subtype.ext h⟩⟩

open scoped BigOperators

noncomputable instance [∀ i, Fintype (β i)] : Fintype {C : Finset (Sigma β) // ChoiceSet C} :=
  Fintype.ofEquiv _ (choiceEquiv (β := β))

theorem card_choiceSet [∀ i, Fintype (β i)] :
    Fintype.card {C : Finset (Sigma β) // ChoiceSet C} = ∏ i, (Fintype.card (β i) + 1) := by
  classical
  rw [← Fintype.card_congr (choiceEquiv (β := β)), Fintype.card_pi]
  simp

#print axioms choiceEquiv
#print axioms card_choiceSet

abbrev LabelCode (L : ℕ) := (Fin 5 → Option (Fin L)) × Option (Fin 2)

def AllMandatory {L : ℕ} (a : LabelCode L) : Prop :=
  ∀ i, (a.1 i).isSome = true

noncomputable def allMandatoryEquiv (L : ℕ) :
    ((Fin 5 → Fin L) × Option (Fin 2)) ≃ {a : LabelCode L // AllMandatory a} :=
  Equiv.ofBijective (fun p => ⟨(fun i => some (p.1 i), p.2), fun _ => rfl⟩)
    ⟨by
      intro p q hh
      have h := congrArg Subtype.val hh
      exact Prod.ext (funext fun i => Option.some.inj (congrFun (congrArg Prod.fst h) i))
        (congrArg (fun x : LabelCode L => x.2) h), by
      intro a
      let f (i : Fin 5) : Fin L := (a.val.1 i).get (a.property i)
      refine ⟨(f, a.val.2), Subtype.ext (Prod.ext (funext fun i => ?_) rfl)⟩
      change some (f i) = a.val.1 i
      exact Option.some_get _
    ⟩

noncomputable section
open Classical

theorem missing_mandatory_count (L : ℕ) :
    Fintype.card {a : LabelCode L // ¬ AllMandatory a} =
      3 * ((L+1)^5-L^5) := by
  rw [Fintype.card_subtype_compl, ← Fintype.card_congr (allMandatoryEquiv L)]
  simp [LabelCode, Fintype.card_prod, Fintype.card_option, Nat.mul_sub_left_distrib, Nat.mul_comm]

end
#print axioms missing_mandatory_count
end KiwiLean.AuditD7
