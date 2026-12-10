module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Independent threshold comparisons and splitting shared tests in Audit C3. -/

@[expose] public section
namespace KiwiLean.AuditC3

open Finset

/-- The mass of one assignment of independent Bernoulli comparisons. -/
noncomputable def bernoulliWeight {α : Type*} [Fintype α] (x : ℝ) (w : α → Bool) : ℝ :=
  ∏ a, if w a then x else 1-x

/-- Average a real function over independent comparisons, each with success probability x. -/
noncomputable def bernoulliAvg {α : Type*} [Fintype α] (x : ℝ) (f : (α → Bool) → ℝ) : ℝ := by
  classical
  exact ∑ w, bernoulliWeight x w * f w

noncomputable def eventValue (E : Prop) : ℝ := by
  classical
  exact if E then 1 else 0

/-- Probability of an event in the finite comparison space. -/
noncomputable def bernoulliProb {α : Type*} [Fintype α] (x : ℝ)
    (E : (α → Bool) → Prop) : ℝ :=
  bernoulliAvg x fun w => eventValue (E w)

theorem bernoulliWeight_nonneg {α : Type*} [Fintype α] {x : ℝ} (hx : 0 ≤ x)
    (hx₁ : x ≤ 1) (w : α → Bool) : 0 ≤ bernoulliWeight x w := by
  apply prod_nonneg
  intro a _
  split
  · exact hx
  · exact sub_nonneg.mpr hx₁

theorem bernoulliAvg_mono {α : Type*} [Fintype α] {x : ℝ} (hx : 0 ≤ x)
    (hx₁ : x ≤ 1) {f g : (α → Bool) → ℝ} (h : ∀ w, f w ≤ g w) :
    bernoulliAvg x f ≤ bernoulliAvg x g := by
  classical
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (bernoulliWeight_nonneg hx hx₁ w)

theorem bernoulliAvg_add {α : Type*} [Fintype α] (x : ℝ) (f g : (α → Bool) → ℝ) :
    bernoulliAvg x (fun w => f w + g w) = bernoulliAvg x f + bernoulliAvg x g := by
  classical
  simp only [bernoulliAvg, mul_add, sum_add_distrib]

theorem bernoulliAvg_const {α : Type*} [Fintype α] (x c : ℝ) :
    bernoulliAvg x (fun _ : α → Bool => c) = c := by
  classical
  have hm : (∑ w : α → Bool, bernoulliWeight x w) = 1 := by
    simp only [bernoulliWeight]
    rw [← Fintype.piFinset_univ]
    exact (sum_prod_piFinset (ι := α) (univ : Finset Bool)
      (fun _ b => if b then x else 1-x)).trans (by simp)
  rw [bernoulliAvg, ← sum_mul, hm, one_mul]

/-- Reindexing the coordinates preserves the distribution. -/
theorem bernoulliAvg_reindex {α β : Type*} [Fintype α] [Fintype β] (x : ℝ)
    (e : α ≃ β) (f : (α → Bool) → ℝ) :
    bernoulliAvg x (fun w : β → Bool => f (w ∘ e)) = bernoulliAvg x f := by
  classical
  unfold bernoulliAvg
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _ (fun w => ?_)
  have he : (e.symm.arrowCongr (Equiv.refl Bool)) w = w ∘ e := rfl
  rw [he]
  congr 1
  exact (e.prod_comp fun a => if w a then x else 1-x).symm

/-- Independent comparison spaces can be averaged one after the other. -/
theorem bernoulliAvg_sum {α β : Type*} [Fintype α] [Fintype β] (x : ℝ)
    (f : (α ⊕ β → Bool) → ℝ) :
    bernoulliAvg x f =
      bernoulliAvg x (fun a => bernoulliAvg x (fun b => f (Sum.elim a b))) := by
  classical
  let _ : DecidableEq (α ⊕ β) := Classical.decEq _
  unfold bernoulliAvg
  calc
    _ = ∑ w : (α → Bool) × (β → Bool),
        (bernoulliWeight x w.1 * bernoulliWeight x w.2)*f (Sum.elim w.1 w.2) := by
      refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β Bool)
        (fun w => bernoulliWeight x w * f w)
        (fun w => (bernoulliWeight x w.1 * bernoulliWeight x w.2)*f (Sum.elim w.1 w.2))
        (fun w => ?_)
      have hw : Sum.elim (fun a => w (Sum.inl a)) (fun b => w (Sum.inr b)) = w := by
        funext a
        cases a <;> rfl
      change bernoulliWeight x w * f w =
        (bernoulliWeight x (fun a => w (Sum.inl a)) *
          bernoulliWeight x (fun b => w (Sum.inr b)))*
          f (Sum.elim (fun a => w (Sum.inl a)) (fun b => w (Sum.inr b)))
      simp only [hw, bernoulliWeight, Fintype.prod_sum_type]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      rw [mul_assoc]

private theorem eventValue_orbit_le {p q r s : Prop}
    (h₁ : p ∨ q → r ∨ s) (h₂ : p ∧ q → r ∧ s) :
    eventValue p + eventValue q ≤ eventValue r + eventValue s := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp_all [eventValue]

private def compSite {α β : Type*} [DecidableEq β] (map : β → α) (replaced : Finset β)
    (k : β) : α ⊕ β := if k ∈ replaced then Sum.inr k else Sum.inl (map k)

/-- Expanding the replaced set makes one more feature use its fresh coordinate. -/
private def hybridWin {α β ι : Type*} [DecidableEq β] (map : β → α)
    (req : ι → Finset β) (replaced : Finset β) (w : α ⊕ β → Bool) : Prop :=
  ∃ i, ∀ k ∈ req i, w (compSite map replaced k) = true

private theorem hybridWin_insert_le {α β ι : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (map : β → α) (req : ι → Finset β) (hd : ∀ i, Set.InjOn map (req i))
    (s : Finset β) {j : β} (hjs : j ∉ s) :
    bernoulliProb x (hybridWin map req s) ≤ bernoulliProb x (hybridWin map req (insert j s)) := by
  let old : α ⊕ β := Sum.inl (map j)
  let fresh : α ⊕ β := Sum.inr j
  let swap := Equiv.swap old fresh
  let W := hybridWin map req s
  let V := hybridWin map req (insert j s)
  have hjold : compSite map s j = old := by simp [compSite, hjs, old]
  have hjfresh : compSite map (insert j s) j = fresh := by simp [compSite, fresh]
  have hsite (k : β) (hk : k ≠ j) : compSite map (insert j s) k = compSite map s k := by
    simp [compSite, hk]
  have hfresh (k : β) : compSite map s k ≠ fresh := by
    by_cases hk : k ∈ s
    · have hne : k ≠ j := fun h => hjs (h ▸ hk)
      simp [compSite, hk, fresh, hne]
    · simp [compSite, hk, fresh]
  have hold (i : ι) (hj : j ∈ req i) (k : β) (hk : k ∈ req i) (hne : k ≠ j) :
      compSite map s k ≠ old := by
    by_cases hks : k ∈ s
    · simp [compSite, hks, old]
    · intro he
      apply hne
      exact hd i hk hj (by simpa [compSite, hks, old] using he)
  have htrans (w : α ⊕ β → Bool) (hw : W w) : V w ∨ V (w ∘ swap) := by
    obtain ⟨i, hi⟩ := hw
    by_cases hj : j ∈ req i
    · right
      refine ⟨i, fun k hk => ?_⟩
      by_cases hkj : k = j
      · subst k
        simpa only [hjfresh, Function.comp_apply, swap, Equiv.swap_apply_right, ← hjold] using hi j hj
      · simp only [hsite k hkj, Function.comp_apply, swap,
          Equiv.swap_apply_of_ne_of_ne (hold i hj k hk hkj) (hfresh k)]
        exact hi k hk
    · exact Or.inl ⟨i, fun k hk => by
        rw [hsite k (fun h => hj (h ▸ hk))]
        exact hi k hk⟩
  have hswap (w : α ⊕ β → Bool) : (w ∘ swap) ∘ swap = w := by
    funext k
    simp only [Function.comp_apply, swap, Equiv.swap_apply_self]
  have hfalse (w : α ⊕ β → Bool) (h : w old = false) (hw : W w) :
      V w ∧ V (w ∘ swap) := by
    obtain ⟨i, hi⟩ := hw
    have hnone (k : β) (hk : k ∈ req i) : compSite map s k ≠ old := by
      intro he
      have hc := hi k hk
      rw [he, h] at hc
      exact Bool.noConfusion hc
    have hsame (k : β) (hk : k ∈ req i) : compSite map (insert j s) k = compSite map s k :=
      hsite k fun he => hnone k hk (he.symm ▸ hjold)
    exact ⟨⟨i, fun k hk => by rw [hsame k hk]; exact hi k hk⟩,
      ⟨i, fun k hk => by
        simp only [hsame k hk, Function.comp_apply, swap, Equiv.swap_apply_of_ne_of_ne (hnone k hk) (hfresh k)]
        exact hi k hk⟩⟩
  have hsame (w : α ⊕ β → Bool) (h : w old = w fresh) (hw : W w) : V w := by
    obtain ⟨i, hi⟩ := hw
    refine ⟨i, fun k hk => ?_⟩
    by_cases he : k = j
    · subst k
      rw [hjfresh, ← h, ← hjold]
      exact hi j hk
    · rw [hsite k he]
      exact hi k hk
  have hpoint (w : α ⊕ β → Bool) :
      eventValue (W w) + eventValue (W (w ∘ swap)) ≤
        eventValue (V w) + eventValue (V (w ∘ swap)) := by
    apply eventValue_orbit_le
    · rintro (hw | hw)
      · exact htrans w hw
      · have h := htrans (w ∘ swap) hw
        rw [hswap] at h
        exact h.symm
    · rintro ⟨hw, hw'⟩
      by_cases h₁ : w old = false
      · exact hfalse w h₁ hw
      by_cases h₂ : w fresh = false
      · have h := hfalse (w ∘ swap)
          (by simpa only [Function.comp_apply, swap, Equiv.swap_apply_left] using h₂) hw'
        rw [hswap] at h
        exact h.symm
      have he : w old = w fresh :=
        (Bool.eq_true_of_not_eq_false h₁).trans (Bool.eq_true_of_not_eq_false h₂).symm
      refine ⟨hsame w he hw, hsame (w ∘ swap) ?_ hw'⟩
      simpa only [Function.comp_apply, swap, Equiv.swap_apply_left, Equiv.swap_apply_right] using he.symm
  have h := bernoulliAvg_mono hx hx₁ hpoint
  rw [bernoulliAvg_add, bernoulliAvg_add,
    bernoulliAvg_reindex x swap (fun w => eventValue (W w)),
    bernoulliAvg_reindex x swap (fun w => eventValue (V w))] at h
  change bernoulliAvg x (fun w => eventValue (W w)) ≤ bernoulliAvg x (fun w => eventValue (V w))
  linarith only [h]

/-- Splitting shared inputs into independent comparison flags can only increase
the chance that some test passes, if no single test uses a label twice. -/
theorem bernoulliProb_union_requirements_le {α β ι : Type*} [Fintype α] [Fintype β]
    {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (map : β → α) (req : ι → Finset β) (hd : ∀ i, Set.InjOn map (req i)) :
    bernoulliProb x (fun w : α → Bool => ∃ i, ∀ k ∈ req i, w (map k) = true) ≤
      bernoulliProb x (fun w : β → Bool => ∃ i, ∀ k ∈ req i, w k = true) := by
  classical
  have h (s : Finset β) :
      bernoulliProb x (hybridWin map req ∅) ≤ bernoulliProb x (hybridWin map req s) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih => exact ih.trans (hybridWin_insert_le hx hx₁ map req hd s hj)
  have hfinal := h univ
  unfold bernoulliProb at hfinal ⊢
  rw [bernoulliAvg_sum, bernoulliAvg_sum] at hfinal
  simpa only [hybridWin, compSite, notMem_empty, mem_univ, ite_false, ite_true,
    Sum.elim_inl, Sum.elim_inr, bernoulliAvg_const] using hfinal

end KiwiLean.AuditC3

#print axioms KiwiLean.AuditC3.bernoulliProb_union_requirements_le
