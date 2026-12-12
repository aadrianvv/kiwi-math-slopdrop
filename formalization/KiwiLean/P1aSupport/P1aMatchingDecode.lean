module

public import KiwiLean.P1aSupport.P1aMatchingGadget

@[expose] public section

namespace KiwiLean.P1a

abbrev MatchSlot (P : Type*) (d t : ℕ) := (P × Fin d) ⊕ (P × Fin t)

def routed {X P C : Type*} {d t : ℕ}
    (f : MatchLeft X P C → MatchRight P C d t) (x : X) : MatchSlot P d t → Prop
  | .inl y => ∃ i : C, f (.inl x) = .inl (y.1,i) ∧ f (.inr (y.1,i)) = .inr (.inl y)
  | .inr y => f (.inl x) = .inr (.inr y)

theorem routed_unique {X P C : Type*} {d t : ℕ}
    (f : MatchLeft X P C → MatchRight P C d t) (x : X)
    {s u : MatchSlot P d t} (hs : routed f x s) (hu : routed f x u) : s=u := by
  cases s with
  | inl s =>
    obtain ⟨i,hi,his⟩ := hs
    cases u with
    | inl u =>
      obtain ⟨j,hj,hju⟩ := hu
      have h := Sum.inl.inj (hi.symm.trans hj)
      rw [h] at his
      exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj (his.symm.trans hju)))
    | inr u => have hh := hi.symm.trans hu; cases hh
  | inr s =>
    cases u with
    | inl u =>
      obtain ⟨_,hi,_⟩ := hu
      have hh := hi.symm.trans hs; cases hh
    | inr u =>
      exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj (hs.symm.trans hu)))

theorem routed_left_unique {X P C : Type*} {d t : ℕ}
    (f : MatchLeft X P C → MatchRight P C d t) (hf : Function.Injective f)
    {x y : X} {s : MatchSlot P d t} (hx : routed f x s) (hy : routed f y s) : x=y := by
  cases s with
  | inl s =>
    obtain ⟨i,hi,his⟩ := hx
    obtain ⟨j,hj,hjs⟩ := hy
    have h := Sum.inr.inj (hf (his.trans hjs.symm))
    rw [h] at hi
    exact Sum.inl.inj (hf (hi.trans hj.symm))
  | inr s => exact Sum.inl.inj (hf (hx.trans hy.symm))

theorem routed_total {X P C : Type*} [DecidableEq P] [DecidableEq C] {d t : ℕ}
    (color : X→C) (w g : P → X → ℝ) (W : P → C → ℝ)
    (f : MatchLeft X P C → MatchRight P C d t) (hf : Function.Injective f)
    (hp : ∀ a,0<matchingGadget color w g W a (f a)) (x : X) :
    ∃ s,routed f x s := by
  rcases h : f (.inl x) with u | (u | u)
  · rcases u with ⟨l,i⟩
    rcases h' : f (.inr (l,i)) with v | (v | v)
    · have hpos := hp (.inr (l,i)); rw [h'] at hpos
      by_cases he : (l,i)=v
      · subst v
        have hh := hf (h.trans h'.symm); cases hh
      · simp [matchingGadget,he] at hpos
    · rcases v with ⟨m,j⟩
      have hpos := hp (.inr (l,i)); rw [h'] at hpos
      have hlm : l=m := by by_contra hn; simp [matchingGadget,hn] at hpos
      subst m
      exact ⟨.inl (l,j),i,h,h'⟩
    · have hpos := hp (.inr (l,i)); rw [h'] at hpos
      simp [matchingGadget] at hpos
  · have hpos := hp (.inl x); rw [h] at hpos
    simp [matchingGadget] at hpos
  · exact ⟨.inr u,h⟩

theorem routed_surjective {X P C : Type*} [DecidableEq P] [DecidableEq C] {d t : ℕ}
    (color : X→C) (w g : P → X → ℝ) (W : P → C → ℝ)
    (f : MatchLeft X P C → MatchRight P C d t) (hf : Function.Surjective f)
    (hp : ∀ a,0<matchingGadget color w g W a (f a)) (s : MatchSlot P d t) :
    ∃ x,routed f x s := by
  rcases s with ⟨l,j⟩ | ⟨l,j⟩
  · obtain ⟨a,ha⟩ := hf (.inr (.inl (l,j)))
    cases a with
    | inl x =>
      have hpos := hp (.inl x); rw [ha] at hpos
      simp [matchingGadget] at hpos
    | inr u =>
      rcases u with ⟨m,i⟩
      have hpos := hp (.inr (m,i)); rw [ha] at hpos
      have hml : m=l := by by_contra hn; simp [matchingGadget,hn] at hpos
      subst m
      obtain ⟨a,ha'⟩ := hf (.inl (l,i))
      cases a with
      | inl x => exact ⟨x,i,ha',ha⟩
      | inr v =>
        have hpos' := hp (.inr v); rw [ha'] at hpos'
        by_cases he : v=(l,i)
        · subst v
          rw [ha] at ha'
          contradiction
        · simp [matchingGadget,he] at hpos'
  · obtain ⟨a,ha⟩ := hf (.inr (.inr (l,j)))
    cases a with
    | inl x => exact ⟨x,ha⟩
    | inr u =>
      have hpos := hp (.inr u); rw [ha] at hpos
      simp [matchingGadget] at hpos

theorem routed_equiv {X P C : Type*} [DecidableEq P] [DecidableEq C] {d t : ℕ}
    (color : X→C) (w g : P → X → ℝ) (W : P → C → ℝ)
    (f : MatchLeft X P C → MatchRight P C d t) (hf : Function.Bijective f)
    (hp : ∀ a,0<matchingGadget color w g W a (f a)) :
    ∃ e : X ≃ MatchSlot P d t, ∀ x,routed f x (e x) := by
  classical
  have H := routed_total color w g W f hf.injective hp
  let a : X → MatchSlot P d t := fun x => Classical.choose (H x)
  have ha (x : X) : routed f x (a x) := Classical.choose_spec (H x)
  have hi : Function.Injective a := by
    intro x y h
    exact routed_left_unique f hf.injective (ha x) (h ▸ ha y)
  have hs : Function.Surjective a := by
    intro s
    obtain ⟨x,hx⟩ := routed_surjective color w g W f hf.surjective hp s
    exact ⟨x,routed_unique f x (ha x) hx⟩
  exact ⟨Equiv.ofBijective a ⟨hi,hs⟩,ha⟩

#print axioms routed_equiv
end KiwiLean.P1a
