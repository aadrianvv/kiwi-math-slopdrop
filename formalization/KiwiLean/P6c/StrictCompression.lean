import KiwiLean.P6c.TwoLayerCount
import Mathlib.Data.Finset.Sort

/-! Strict compression on actual linear extensions, not just order-polynomial fibers. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private def rankings (N : B → Finset A) : Finset ((A ⊕ B) → ℕ) := by
  classical
  letI := layerOrder N
  exact (KiwiLean.P6a.orders (A ⊕ B) (Fintype.card (A ⊕ B) - 1)).filter Function.Injective

private theorem mem_rankings {N : B → Finset A} {w : (A ⊕ B) → ℕ} :
    w ∈ rankings N ↔
      (∀ j a, a ∈ N j → w (.inl a) ≤ w (.inr j)) ∧
        (∀ x, w x ≤ Fintype.card (A ⊕ B) - 1) ∧ Function.Injective w := by
  classical
  let _ : PartialOrder (A ⊕ B) := layerOrder N
  change w ∈ (KiwiLean.P6a.orders (A ⊕ B) _).filter Function.Injective ↔ _
  rw [mem_filter,KiwiLean.P6a.mem_orders]
  constructor
  · rintro ⟨⟨hm,hk⟩,hi⟩
    exact ⟨fun j a ha ↦ hm (show LayerLE N (.inl a) (.inr j) from ha),hk,hi⟩
  · rintro ⟨hm,hk,hi⟩
    refine ⟨⟨?_,hk⟩,hi⟩
    rintro (a | b) (a' | b') h
    · change a=a' at h
      rw [h]
    · exact hm b' a h
    · exact False.elim (show False from h)
    · change b=b' at h
      rw [h]

private def exchange (b c : B) : (A ⊕ B) ≃ (A ⊕ B) :=
  Equiv.sumCongr (Equiv.refl A) (Equiv.swap b c)

omit [Fintype A] [Fintype B] [DecidableEq A] in
private theorem exchange_inl (b c : B) (a : A) :
    exchange b c (.inl a) = .inl a := rfl
omit [Fintype A] [Fintype B] [DecidableEq A] in
private theorem exchange_inr (b c j : B) :
    (@exchange A B _ b c) (.inr j) = .inr (Equiv.swap b c j) := rfl
omit [Fintype A] [Fintype B] in
private theorem exchange_involutive (b c : B) : Function.Involutive (@exchange A B _ b c) := by
  rintro (a | j)
  · rfl
  · simp [exchange]

private def fit (S : Finset A) (w : (A ⊕ B) → ℕ) (j : B) : Prop :=
  ∀ a ∈ S, w (.inl a) ≤ w (.inr j)

private def moveRanks (N : B → Finset A) (b c : B) (w : (A ⊕ B) → ℕ) :
    (A ⊕ B) → ℕ := by
  classical
  exact if fit (N c) w b then w else w ∘ exchange b c

private def restoreRanks (N : B → Finset A) (b c : B) (w : (A ⊕ B) → ℕ) :
    (A ⊕ B) → ℕ := by
  classical
  exact if fit (N c) w c then w else w ∘ exchange b c

private theorem restored (N : B → Finset A) (b c : B) (w : (A ⊕ B) → ℕ)
    (hw : w ∈ rankings N) : restoreRanks N b c (moveRanks N b c w) = w := by
  classical
  by_cases h : fit (N c) w b
  · have hc : fit (N c) w c := (mem_rankings.mp hw).1 c
    simp [moveRanks,restoreRanks,h,hc]
  · have hc : ¬ fit (N c) (w ∘ exchange b c) c := by
      simpa [fit,Function.comp_apply,exchange_inl,exchange_inr,Equiv.swap_apply_right] using h
    rw [moveRanks,ite_eq_right h,restoreRanks,ite_eq_right hc]
    funext x
    exact congrArg w (exchange_involutive b c x)

private theorem move_mem (N : B → Finset A) (b c : B) (hbc : b ≠ c)
    (w : (A ⊕ B) → ℕ) (hw : w ∈ rankings N) :
    moveRanks N b c w ∈ rankings (compressPair N b c) := by
  classical
  obtain ⟨hm,hbd,hi⟩ := mem_rankings.mp hw
  by_cases h : fit (N c) w b
  · rw [moveRanks,ite_eq_left h,mem_rankings]
    refine ⟨?_,hbd,hi⟩
    intro j a ha
    by_cases hj : j=b
    · subst j
      simp [compressPair] at ha
      exact ha.elim (hm b a) (h a)
    · by_cases hj' : j=c
      · subst j
        simp [compressPair,hbc.symm] at ha
        exact hm c a ha.2
      · exact hm j a (by simpa [compressPair,hj,hj'] using ha)
  · rw [moveRanks,ite_eq_right h,mem_rankings]
    refine ⟨?_,fun x ↦ hbd _,hi.comp (exchange b c).injective⟩
    have H : w (.inr b) < w (.inr c) := by
      obtain ⟨a,ha,hh⟩ : ∃ a ∈ N c, ¬w (.inl a) ≤ w (.inr b) := by
        simpa [fit,not_forall] using h
      exact (lt_of_not_ge hh).trans_le (hm c a ha)
    intro j a ha
    by_cases hj : j=b
    · subst j
      simp [compressPair] at ha
      simpa [Function.comp_apply,exchange_inl,exchange_inr,Equiv.swap_apply_left] using
        ha.elim (fun h₁ ↦ (hm b a h₁).trans H.le) (hm c a)
    · by_cases hj' : j=c
      · subst j
        simp [compressPair,hbc.symm] at ha
        simpa [Function.comp_apply,exchange_inl,exchange_inr,Equiv.swap_apply_right] using hm b a ha.1
      · simpa [Function.comp_apply,exchange_inl,exchange_inr,Equiv.swap_apply_of_ne_of_ne hj hj'] using
          hm j a (by simpa [compressPair,hj,hj'] using ha)


private theorem witness_ranks (N : B → Finset A) (b c : B) (hbc : b ≠ c)
    (a a' : A) (ha : a ∉ N c) (ha' : a' ∉ N b) :
    ∃ w ∈ rankings (compressPair N b c),
      w (.inr c) < w (.inl a) ∧ w (.inr c) < w (.inl a') := by
  classical
  let V := A ⊕ B
  let p : V → ℕ
    | .inl z => if z=a ∨ z=a' then 2 else 0
    | .inr j => if j=c then 1 else 3
  let n := Fintype.card V
  let i : V ≃ Fin n := Fintype.equivFin V
  let key (v : V) := p v*n+(i v).val
  have hkey : ∀ {u v}, p u < p v → key u < key v := by
    intro u v huv
    have H := Nat.mul_le_mul_right n (Nat.succ_le_of_lt huv)
    rw [Nat.succ_mul] at H
    have hi := (i u).isLt
    dsimp [key]
    omega
  have hi : Function.Injective key := by
    intro u v h
    rcases lt_trichotomy (p u) (p v) with hp | hp | hp
    · exact False.elim ((hkey hp).ne h)
    · apply i.injective
      apply Fin.ext
      change p u*n+(i u).val = p v*n+(i v).val at h
      rw [hp] at h
      omega
    · exact False.elim ((hkey hp).ne h.symm)
  let _ : LinearOrder V := LinearOrder.lift' key hi
  let J : V ≃o Fin n := (Fintype.orderIsoFinOfCardEq V rfl).symm
  let w (v : V) := (J v).val
  have hlt : ∀ {u v : V}, p u < p v → w u < w v := by
    intro u v h
    exact J.lt_iff_lt.mpr (show key u < key v from hkey h)
  refine ⟨w,mem_rankings.mpr ⟨?_,fun v ↦ Nat.le_sub_one_of_lt (J v).isLt,?_⟩,?_,?_⟩
  · intro j z hz
    apply (hlt ?_).le
    by_cases hj : j=c
    · subst j
      simp [compressPair,hbc.symm] at hz
      have hza : z ≠ a := fun h ↦ ha (h ▸ hz.2)
      have hza' : z ≠ a' := fun h ↦ ha' (h ▸ hz.1)
      simp [p,hza,hza']
    · simp [p,hj]
      split <;> decide
  · intro u v h
    exact J.injective (Fin.ext h)
  · apply hlt
    simp [p]
  · apply hlt
    simp [p]

/-- If the two original neighborhoods are incomparable, the degree-preserving
union/intersection compression strictly increases the number of linear extensions. -/
theorem compressPair_extensions_lt (N : B → Finset A) (b c : B)
    (hbc : b ≠ c) (h₁ : ¬ N b ⊆ N c) (h₂ : ¬ N c ⊆ N b) :
    layerExtensionCount N < layerExtensionCount (compressPair N b c) := by
  classical
  let f : rankings N → rankings (compressPair N b c) :=
    fun w ↦ ⟨moveRanks N b c w.val, move_mem N b c hbc w.val w.property⟩
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    have he := congrArg (fun w : rankings (compressPair N b c) ↦ restoreRanks N b c w.val) h
    change restoreRanks N b c (moveRanks N b c u.val) =
      restoreRanks N b c (moveRanks N b c v.val) at he
    simpa only [restored N b c u.val u.property,restored N b c v.val v.property] using he
  have hn : ¬ Function.Surjective f := by
    intro h
    obtain ⟨a,ha,ha₀⟩ := Finset.not_subset.mp h₁
    obtain ⟨a',ha',ha'₀⟩ := Finset.not_subset.mp h₂
    obtain ⟨w,hw,hc,hc'⟩ := witness_ranks N b c hbc a a' ha₀ ha'₀
    obtain ⟨v,hv⟩ := h ⟨w,hw⟩
    have he : moveRanks N b c v.val = w := congrArg Subtype.val hv
    have hm := (mem_rankings.mp v.property).1
    by_cases hh : fit (N c) v.val b
    · rw [moveRanks,ite_eq_left hh] at he
      rw [← he] at hc'
      exact (not_le_of_gt hc') (hm c a' ha')
    · rw [moveRanks,ite_eq_right hh] at he
      rw [← he] at hc
      have H : v.val (.inr b) < v.val (.inl a) := by
        simpa [Function.comp_apply,exchange_inl,exchange_inr,Equiv.swap_apply_right] using hc
      exact (not_le_of_gt H) (hm b a ha)
  have hc := Fintype.card_lt_of_injective_not_surjective f hf hn
  change (rankings N).card < (rankings (compressPair N b c)).card
  simpa only [Fintype.card_coe] using hc

/-- Every maximum under fixed lower degrees has totally ordered neighborhoods. -/
theorem optimal_neighborhoods_nested (N : B → Finset A)
    (h : ∀ G : B → Finset A, (∀ a, layerDegree G a = layerDegree N a) →
      layerExtensionCount G ≤ layerExtensionCount N) :
    ∀ b c, N b ⊆ N c ∨ N c ⊆ N b := by
  intro b c
  by_contra hn
  push Not at hn
  have hbc : b ≠ c := fun he ↦ hn.1 (he ▸ Finset.Subset.rfl)
  exact (not_le_of_gt (compressPair_extensions_lt N b c hbc hn.1 hn.2))
    (h (compressPair N b c) (compressPair_degree N b c hbc))

#print axioms compressPair_extensions_lt
#print axioms optimal_neighborhoods_nested
end
end KiwiLean.P6c
