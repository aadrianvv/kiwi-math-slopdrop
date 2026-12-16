import KiwiLean.R412.AncestorBudget

/-!
# R412 §8: three windows per edge, even on a cyclic host

A short path from a fixed point to a specified position of a host
edge either stays on that edge or enters it at an endpoint. The
resulting three intervals meet at most 3(2M+1) occupied half-open bins
at scale r for a radius M*r. Choose one bucket leader for each such
occupied bin, and apply the actual weighted tree-selection theorem.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Finset Tuples

variable {X I A Ω : Type*} {r : ℝ} {M : ℕ}

private theorem floor_step {p q : ℝ} (hr : 0 < r) (h : p-q ≤ M*r) :
    ⌊p/r⌋ ≤ ⌊q/r⌋ + M := by
  have hh : p/r - q/r ≤ M := by rw [← sub_div]; exact (div_le_iff₀ hr).mpr h
  have hu : (⌊p/r⌋ : ℝ) < ⌊q/r⌋ + (M:ℝ) + 1 := by
    linarith [Int.floor_le (p/r),Int.lt_floor_add_one (q/r)]
  have he : ⌊p/r⌋ < ⌊q/r⌋ + (M:ℤ)+1 := by exact_mod_cast hu
  omega

theorem floor_slot {p q : ℝ} (hr : 0 < r) (h : |p-q| ≤ M*r) :
    ∃ k : Fin (2*M+1), ⌊p/r⌋ = ⌊q/r⌋ + k.val - M := by
  have hp := floor_step hr (abs_le.mp h).2
  rw [abs_sub_comm] at h
  have hq := floor_step hr (abs_le.mp h).2
  exact ⟨⟨(⌊p/r⌋ - ⌊q/r⌋ + M).toNat,by omega⟩,by simp; omega⟩

def window (p : X → ℝ) (center : Fin 3 → ℝ) (r : ℝ) (M : ℕ) (x : X) :=
  ∃ j, |p x - center j| ≤ M*r

theorem three_windows (p : X → ℝ) (center : Fin 3 → ℝ) (hr : 0 < r)
    (M : ℕ) (active : X → Prop) (R : X → X → Prop)
    (hR : ∀ x y, active x → active y → ⌊p x/r⌋ = ⌊p y/r⌋ → R x y) :
    ∃ leaders : Finset X, leaders.card ≤ 3*(2*M+1) ∧
      ∀ x, active x → window p center r M x → ∃ z ∈ leaders, R z x := by
  let slot (s : Fin 3 × Fin (2*M+1)) (x : X) :=
    active x ∧ ⌊p x/r⌋ = ⌊center s.1 / r⌋ + s.2.val - M
  let S := {s : Fin 3 × Fin (2*M+1) // ∃ x, slot s x}
  let pick (s : S) := s.property.choose
  refine ⟨univ.image pick,card_image_le.trans ?_,?_⟩
  · have hh := Fintype.card_le_of_injective (fun s : S => s.val) Subtype.val_injective
    simpa [S] using hh
  intro x hx hh
  obtain ⟨j,hj⟩ := hh
  obtain ⟨k,hk⟩ := floor_slot hr hj
  let s : S := ⟨(j,k),x,hx,hk⟩
  have hslot : slot s.val (pick s) := s.property.choose_spec
  exact ⟨pick s,mem_image_of_mem _ (mem_univ s),hR _ _ hslot.1 hx (hslot.2.trans hk.symm)⟩

variable [Fintype X] [Fintype I] [Nonempty I] [Fintype A] [DecidableEq X]
    {w : A → X → ℝ} {R : A → Ω → X → X → Prop} {σ : Ω} {B : ℝ}
    {G : SimpleGraph X} {o : X} {S : Finset X}

/-- A checked crowd test and localized ordinary ancestors suffice for
an ordered bin. The exceptional labels are paid once, not per window. -/
theorem order_from_windows (tickets : A → X → Finset I) (anc bad : I → Finset X)
    (hg : G.Connected) (hF : ∀ i, Forest G o (anc i) S)
    (hB : 0 ≤ B) (hw : ∀ a x, ((tickets a x).card : ℝ) ≤ Fintype.card I * w a x)
    (hσ : ¬overload w R B σ)
    (p : A → X → ℝ) (center : A → Fin 3 → ℝ) (radius : A → ℝ) (hr : ∀ a, 0 < radius a)
    (active : A → X → Prop)
    (hR : ∀ a x y, active a x → active a y →
      ⌊p a x/radius a⌋ = ⌊p a y/radius a⌋ → R a σ x y)
    (hanc : ∀ i x, x ∈ anc i → x ∈ bad i ∨ ∃ a, i ∈ tickets a x ∧ active a x ∧
      window (p a) (center a) (radius a) M x)
    {E : ℝ} (hb : ∑ i, ((bad i).card : ℝ) ≤ Fintype.card I * E) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧
      variation G l ≤ 4*(E + Fintype.card A * ((3*(2*M+1) : ℕ):ℝ) * B) := by
  choose leaders hM hlead using fun a => three_windows (p a) (center a) (hr a) M
    (active a) (R a σ) (hR a)
  refine order_of_buckets tickets anc bad leaders hg hF ?_ hB hw hσ hM hb
  intro i x hx
  rcases hanc i x hx with hh|⟨a,ht,ha,hh⟩
  · exact .inl hh
  exact .inr ⟨a,ht,hlead a x ha hh⟩

end KiwiLean.R412.Routing
