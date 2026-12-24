import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Pi

/-! R418 §8: finite twisted-palette Burnside comparison.  The local palette may
vary by component.  Number each palette separately; one does not assume a
consistent numbering under the group. -/
namespace KiwiLean.R418

set_option linter.style.haveILetI false

open Equiv MulAction

variable {ι : Type*} [Finite ι]

/-- The palette constraints for a single component permutation. -/
def TwistedFixed (σ : Perm ι) (P : ι → Type*) (τ : ∀ i, P i → P (σ i)) :=
  {x : ∀ i, P i // ∀ i, x (σ i) = τ i (x i)}

/-- Ordinary palette fixed colourings, where the natural-number palette label
has to agree along each cycle. -/
def OrdinaryFixed (σ : Perm ι) (c : ι → ℕ) :=
  {x : ∀ i, Fin (c i) // ∀ i, (x (σ i)).val = (x i).val}

lemma equal_on_cycle (σ : Perm ι) (P : ι → Type*) (τ : ∀ i, P i → P (σ i))
    (x y : TwistedFixed σ P τ) {i j : ι} (h : σ.SameCycle i j)
    (he : x.val i = y.val i) : x.val j = y.val j := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero =>
    have e : (σ ^ (0 : ℕ)) i = i := by rw [pow_zero, Equiv.Perm.one_apply]
    exact e.symm ▸ he
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, x.property, y.property, ih]

/-- For each permutation, the entire twisted colouring is determined by the
colours of one representative per cycle. Extend these representative colour
numbers as constants along cycles to obtain an injection into the ordinary
fixed colourings. No return-consistency of the twisted transport is required. -/
noncomputable def twistedFixed_embedding (σ : Perm ι) (P : ι → Type*)
    (τ : ∀ i, P i → P (σ i)) (c : ι → ℕ) (emb : ∀ i, P i ↪ Fin (c i))
    (hc : ∀ i, c (σ i) = c i) : TwistedFixed σ P τ ↪ OrdinaryFixed σ c := by
  classical
  let r : ι → ι := fun i => (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i).out
  have hr : ∀ i, σ.SameCycle (r i) i := fun i =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i))
  have hr' : ∀ i j, σ.SameCycle i j → r i = r j := by
    intro i j h
    exact congrArg Quotient.out (Quotient.sound h : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) j)
  have hcr : ∀ i, c (r i) = c i := by
    intro i
    obtain ⟨n, hn⟩ := (hr i).exists_nat_pow_eq
    have H : ∀ n : ℕ, c ((σ ^ n) (r i)) = c (r i) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,hc,ih]
    exact (H n).symm.trans (congrArg c hn)
  let value (x : TwistedFixed σ P τ) (i : ι) : Fin (c i) :=
    ⟨(emb (r i) (x.val (r i))).val, hcr i ▸ (emb (r i) (x.val (r i))).isLt⟩
  refine ⟨fun x => ⟨value x, ?_⟩, ?_⟩
  · intro i
    change (emb (r (σ i)) (x.val (r (σ i)))).val = (emb (r i) (x.val (r i))).val
    rw [hr' (σ i) i (Equiv.Perm.SameCycle.refl σ i).apply_left]
  · intro x y he
    apply Subtype.ext
    funext i
    apply equal_on_cycle σ P τ x y (hr i)
    apply (emb (r i)).injective
    apply Fin.ext
    exact congrArg (fun z : OrdinaryFixed σ c => (z.val i).val) he

variable {G : Type*} [Group G] [Finite G]

/-- Burnside averaging converts the per-element fixed-point inequalities into
an orbit-count inequality. Both actions are on the same collection of component
positions with the same size classes. -/
theorem twisted_orbit_count_le (σ : G → Perm ι) (P : ι → Type*) [∀ i, Finite (P i)]
    (c : ι → ℕ) (emb : ∀ i, P i ↪ Fin (c i))
    [MulAction G (∀ i, P i)] [MulAction G (∀ i, Fin (c i))]
    (hc : ∀ g i, c (σ g i) = c i)
    (htr : ∀ g i, ∃ τ : P i → P (σ g i), ∀ x : (∀ i, P i), (g • x) (σ g i) = τ (x i))
    (hord : ∀ g (x : ∀ i, Fin (c i)) i, ((g • x) (σ g i)).val = (x i).val) :
    Nat.card (orbitRel.Quotient G (∀ i, P i)) ≤
      Nat.card (orbitRel.Quotient G (∀ i, Fin (c i))) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype ι := Fintype.ofFinite ι
  letI : ∀ i, Fintype (P i) := fun i => Fintype.ofFinite _
  letI : Fintype (orbitRel.Quotient G (∀ i, P i)) := Fintype.ofFinite _
  letI : Fintype (orbitRel.Quotient G (∀ i, Fin (c i))) := Fintype.ofFinite _
  letI : ∀ g : G, Fintype (fixedBy (∀ i, P i) g) := fun g => Fintype.ofFinite _
  letI : ∀ g : G, Fintype (fixedBy (∀ i, Fin (c i)) g) := fun g => Fintype.ofFinite _
  have step (g : G) : Fintype.card (fixedBy (∀ i, P i) g) ≤
      Fintype.card (fixedBy (∀ i, Fin (c i)) g) := by
    choose τ hτ using htr g
    let f : fixedBy (∀ i, P i) g ↪ TwistedFixed (σ g) P τ :=
      ⟨fun x => ⟨x.val, fun i => by have h := hτ i x.val; rw [x.property] at h; exact h⟩,
        fun x y h => Subtype.ext (congrArg (fun z : TwistedFixed (σ g) P τ => z.val) h)⟩
    let emb2 := twistedFixed_embedding (σ g) P τ c emb (hc g)
    let k : OrdinaryFixed (σ g) c ↪ fixedBy (∀ i, Fin (c i)) g :=
      ⟨fun x => ⟨x.val, by
        change g • x.val = x.val
        funext j
        obtain ⟨i,rfl⟩ := (σ g).surjective j
        apply Fin.ext
        exact (hord g x.val i).trans (x.property i).symm⟩,
        fun x y h => Subtype.ext (congrArg (fun z : fixedBy (∀ i, Fin (c i)) g => z.val) h)⟩
    exact Fintype.card_le_of_injective (f.trans (emb2.trans k)) (f.trans (emb2.trans k)).injective
  have hsum : (∑ g : G, Fintype.card (fixedBy (∀ i, P i) g)) ≤
      ∑ g : G, Fintype.card (fixedBy (∀ i, Fin (c i)) g) :=
    Finset.sum_le_sum (fun g _ => step g)
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group, sum_card_fixedBy_eq_card_orbits_mul_card_group] at hsum
  simpa only [Nat.card_eq_fintype_card] using
    (Nat.le_of_mul_le_mul_right hsum (Fintype.card_pos : 0 < Fintype.card G))

end KiwiLean.R418
