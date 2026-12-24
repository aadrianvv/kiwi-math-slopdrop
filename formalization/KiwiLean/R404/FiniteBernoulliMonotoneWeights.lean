import KiwiLean.R404.FiniteBernoulliCouplingWeights
import Mathlib.Data.Fin.Tuple.Basic

/-! R404: iterate the binary transport step to obtain a monotone
coupling of Bernoulli bit weights and conditioning on any finite
downward event. This uses finite sums only, no stochastic-order axiom. -/

noncomputable section

open Set Function
open scoped Classical BigOperators

namespace KiwiLean.R404

section Transport

variable {α β : Type*} [Fintype α] [Fintype β]

theorem eventWeight_preimage_equiv (e : α ≃ β) (w : β → ℝ) (S : Set β) :
    eventWeight (w ∘ e) (e ⁻¹' S) = eventWeight w S :=
  e.sum_comp (fun x => if x ∈ S then w x else 0)

theorem condWeight_preimage_equiv (e : α ≃ β) (w : β → ℝ) (S : Set β) :
    condWeight (w ∘ e) (e ⁻¹' S) = condWeight w S ∘ e := by
  funext x
  unfold condWeight
  rw [eventWeight_preimage_equiv]
  rfl

theorem weightedCoupling_transport_equiv (e : α ≃ β)
    {u v : β → ℝ} {R : β → β → Prop}
    (h : WeightedCoupling (u ∘ e) (v ∘ e) (fun a b => R (e a) (e b))) :
    WeightedCoupling u v R := by
  obtain ⟨q,hq₀,hrow,hcol,hR⟩ := h
  refine ⟨fun x y => q (e.symm x) (e.symm y),fun x y => hq₀ _ _,?_,?_,?_⟩
  · intro x
    calc
      _ = ∑ y, q (e.symm x) y := e.symm.sum_comp _
      _ = _ := by simpa using hrow (e.symm x)
  · intro y
    calc
      _ = ∑ x, q x (e.symm y) := e.symm.sum_comp _
      _ = _ := by simpa using hcol (e.symm y)
  · intro x y hp
    simpa only [e.apply_symm_apply] using hR (e.symm x) (e.symm y) hp

end Transport

def colorBelow {α : Type*} (old new : α → Bool) : Prop :=
  ∀ i, new i = true → old i = true

def DownwardColors {α : Type*} (S : Set (α → Bool)) : Prop :=
  ∀ ⦃old new⦄, old ∈ S → colorBelow old new → new ∈ S

def colorWeight {α : Type*} [Fintype α] (p : ℝ) (bits : α → Bool) : ℝ :=
  ∏ i, boolWeight p (bits i)

theorem colorWeight_nonneg {α : Type*} [Fintype α]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (bits : α → Bool) :
    0 ≤ colorWeight p bits := by
  apply Finset.prod_nonneg
  intro i _
  cases bits i <;> simp [boolWeight,hp₀,sub_nonneg.mpr hp₁]

theorem colorBelow_cons_iff {n : ℕ} (a b : Bool × (Fin n → Bool)) :
    colorBelow ((Fin.consEquiv (fun _ : Fin (n+1) => Bool)) a)
      ((Fin.consEquiv (fun _ : Fin (n+1) => Bool)) b) ↔
      (b.1 = true → a.1 = true) ∧ colorBelow a.2 b.2 := by
  constructor
  · intro h
    exact ⟨h 0,fun j => h j.succ⟩
  · rintro ⟨h0,h⟩ i
    exact Fin.cases h0 (fun j => h j) i

theorem colorWeight_cons {n : ℕ} (p : ℝ) (a : Bool × (Fin n → Bool)) :
    colorWeight p ((Fin.consEquiv (fun _ : Fin (n+1) => Bool)) a) =
      boolProductWeight p (colorWeight p) a := by
  unfold colorWeight boolProductWeight
  rw [Fin.prod_univ_succ]
  rfl

theorem weightedCoupling_color_fin (n : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Set (Fin n → Bool)) (hS : DownwardColors S) :
    WeightedCoupling (colorWeight p) (condWeight (colorWeight p) S) colorBelow := by
  induction n with
  | zero =>
    have he : condWeight (colorWeight p) S = colorWeight p := by
      funext a
      have hw : ∀ b : Fin 0 → Bool, colorWeight p b = 1 := fun _ => by simp [colorWeight]
      by_cases ha : a ∈ S
      · have huniv : S = univ := eq_univ_of_forall (fun b => Subsingleton.elim a b ▸ ha)
        rw [huniv]
        simp [condWeight,eventWeight,hw]
      · have hnil : S = ∅ := eq_empty_iff_forall_notMem.mpr
          (fun b hb => ha (Subsingleton.elim b a ▸ hb))
        rw [hnil]
        simp [condWeight,eventWeight]
    rw [he]
    exact weightedCoupling_refl (colorWeight_nonneg hp₀ hp₁) (fun _ _ h => h)
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    let T := e ⁻¹' S
    have hnest : boolSection T true ⊆ boolSection T false := by
      intro b hb
      exact hS hb ((colorBelow_cons_iff (true,b) (false,b)).mpr ⟨by simp,fun _ h => h⟩)
    have htail (b : Bool) : WeightedCoupling (colorWeight p)
        (condWeight (colorWeight p) (boolSection T b)) colorBelow := by
      apply ih _ ?_
      intro u v hu huv
      exact hS hu ((colorBelow_cons_iff (b,u) (b,v)).mpr ⟨id,huv⟩)
    have h := weightedCoupling_bool_step hp₀ hp₁ (colorWeight_nonneg hp₀ hp₁)
      (fun (_ : Fin n → Bool) _ h => h) T hnest htail
    apply weightedCoupling_transport_equiv e
    rw [← condWeight_preimage_equiv]
    have he : colorWeight p ∘ e = boolProductWeight p (colorWeight p) :=
      funext (colorWeight_cons p)
    rw [he]
    have hr : (fun a b => colorBelow (e a) (e b)) =
        (fun a b => (b.1 = true → a.1 = true) ∧ colorBelow a.2 b.2) :=
      funext fun a => funext fun b => propext (colorBelow_cons_iff a b)
    rw [hr]
    exact h

theorem weightedCoupling_color {α : Type*} [Fintype α] {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Set (α → Bool)) (hS : DownwardColors S) :
    WeightedCoupling (colorWeight p) (condWeight (colorWeight p) S) colorBelow := by
  let j := Fintype.equivFin α
  let e : (Fin (Fintype.card α) → Bool) ≃ (α → Bool) := j.symm.arrowCongr (Equiv.refl Bool)
  have he (w : Fin (Fintype.card α) → Bool) (x : α) : e w x = w (j x) := rfl
  have hr (a b) : colorBelow (e a) (e b) ↔ colorBelow a b := by
    constructor
    · intro h i hi
      have h' := h (j.symm i)
      simpa only [he,j.apply_symm_apply] using h' (by simpa only [he,j.apply_symm_apply] using hi)
    · intro h x
      exact h (j x)
  have hdown : DownwardColors (e ⁻¹' S) := by
    intro a b hu huv
    exact hS hu ((hr a b).mpr huv)
  have h := weightedCoupling_color_fin (Fintype.card α) hp₀ hp₁ (e ⁻¹' S) hdown
  apply weightedCoupling_transport_equiv e
  rw [← condWeight_preimage_equiv]
  have hw : colorWeight p ∘ e = colorWeight p := by
    funext w
    change colorWeight p (e w) = colorWeight p w
    unfold colorWeight
    simp only [he]
    exact j.prod_comp (fun i => boolWeight p (w i))
  rw [hw]
  simpa only [hr] using h

#print axioms weightedCoupling_color

end KiwiLean.R404
