import KiwiLean.R399.ProxyTransduction

/-!
# R399 §§1–2: translinearity implies linear higher-type growth

The witness for each depth is uniform over the original class. This
direct proof uses the fixed four-mark transduction from ProxyTransduction;
no separate higher-type theorem is assumed. The successor step is allowed
to use a new translinearity constant, not a simultaneous bound on all
formulas.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

universe u

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem selected_higherType_injective (row : V → V → Prop) (A : Finset V) (j : ℕ) :
    Set.InjOn (higherType row A j) (↑A : Set V) := by
  intro x hx y hy he
  induction j with
  | zero =>
    change x ∈ A at hx
    change y ∈ A at hy
    change openType row A x = openType row A y at he
    simpa [openType,hx,hy] using he
  | succ j ih => exact ih (higherType_pred he)

theorem higherType_lower (row : V → V → Prop) (A : Finset V) (j : ℕ) :
    A.card ≤ (labels (higherType row A j)).card := by
  exact card_le_card_of_injOn _ (fun x _ => mem_labels.mpr ⟨x,rfl⟩)
    (selected_higherType_injective row A j)

theorem openType_upper (row : V → V → Prop) {a : ℕ} (ht : TraceBound row a)
    (A : Finset V) (ha : A.Nonempty) :
    (labels (openType row A)).card ≤ (a+1)*A.card := by
  apply card_labels_of_traces _ row A ht ha
  intro x hx y hy he
  simp [openType,hx,hy,(agree_iff_trace row).mp he]

variable {𝒞 : GraphClass.{u}}

/-- Every translinear class has the refiner bound used in §5 at each
fixed depth, with the exact two-bit higher types of §2. -/
theorem Translinear.higher_type_bound (h : Translinear 𝒞) (j : ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), 𝒞 G →
      Refiner G.Adj (fun A => higherType G.Adj A j) b := by
  suffices hh : ∃ b : ℕ, 1 ≤ b ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), 𝒞 G →
      ∀ A : Finset V, A.Nonempty → (labels (higherType G.Adj A j)).card ≤ b*A.card by
    obtain ⟨b,hb,hb'⟩ := hh
    refine ⟨b,hb,?_⟩
    intro W _ G hG
    exact ⟨fun _ _ hab _ _ he => higherType_refines hab j he,
      fun _ _ _ he => higherType_agree he,fun A => higherType_lower _ A j,hb' G hG⟩
  induction j with
  | zero =>
    obtain ⟨a,_,ht⟩ := h.trace_bound
    refine ⟨a+1,by omega,?_⟩
    intro W _ G hG A ha
    exact openType_upper G.Adj (ht G hG) A ha
  | succ j ih =>
    obtain ⟨b,hb,hb'⟩ := ih
    obtain ⟨a,_,ht⟩ := h.full_domain (MarkedFO.proxyFormula j)
    refine ⟨(a+1)*3*b,Nat.mul_pos (Nat.mul_pos (Nat.succ_pos a) (by decide)) hb,?_⟩
    intro W _ G hG A ha
    rw [Nat.mul_assoc]
    exact (higherType_step_bound G A ha j (ht G hG)).trans
      (Nat.mul_le_mul_left _ (hb' G hG A ha))

end KiwiLean.R399
