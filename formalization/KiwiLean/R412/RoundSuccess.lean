import KiwiLean.R412.RationalRound

/-!
# R412: the complete finite-tape calculation

The fresh grid uses the same slot for each base edge even under
reversal. All tape lengths and thresholds are deterministic. The
geometric application supplies the correctness of the computed
joint metric and its conditional anti-concentration estimate.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Perturbation.Exact
open Bump Bump.Exact Adaptive Adaptive.ExactLP Shifts.Exact PrivateGrid

def supplyBits (n e M N m l w T t : ℕ) :=
  RandomClock.tapeBits n M N m T + (paintBits n l M t + w * (e*((l+4)*(M*n))))

theorem card_supply (X E : Type*) [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (M N m l w T t : ℕ) :
    Fintype.card (Supply X E M N m l (2^w) T t) =
      2^supplyBits (Fintype.card X) (Fintype.card E) M N m l w T t := by
  unfold Supply
  rw [Fintype.card_prod,Fintype.card_prod,RandomClock.card_tape,card_blocks,
    Fintype.card_fun,Fintype.card_fin]
  simp only [Slots,Fintype.card_prod,Fintype.card_fin,supplyBits,← pow_mul,← pow_add]

namespace Menu

variable {X I E A L ι : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype A] [Fintype ι] [DecidableEq ι] {j N m l k T t b : ℕ} {n : E → ℕ}
    (Z : Menu X I E A) (B : Tables X I L E N m n)
    {P : System ι m} {o : List ι} {x : X} {hm : 0 < 4096*j} [NeZero k]

theorem success (hv : ∀ y, y ∈ B.vertices)
    (hj : 1 ≤ j) (hn : 2*Fintype.card X ≤ 2^j) (ht : 2*(l+4) ≤ t)
    (h₁ : prob (fun u : RandomClock.Tape X (4096*j) N m T =>
      Z.generate B l P o b x hm u = none) ≤ 1/2)
    (h₂ : ∀ u : RandomClock.Tape X (4096*j) N m T, ∀ s,
      Z.generate B l P o b x hm u = some s → ∃ D : PseudoMetricSpace X, Scores s.d D ∧
        ∀ W : Series D l (4096*j), prob (fun σ : Slots X E l (4096*j) → Fin k =>
          Z.fails B s W.color σ = true) ≤ 1/2) :
    let bad := fun u : Supply X E (4096*j) N m l k T t => Z.run B P o b x hm u = none
    prob bad ≤ 7/8 ∧ ∃ c : ℝ, HasSum (rejectPrefix bad) c ∧ c ≤ 8 := by
  intro bad
  suffices hh : prob bad ≤ 7/8 from ⟨hh,expected_eight _ hh⟩
  refine three_tapes (Z.generate B l P o b x hm)
    (fun s => paint s.d B.vertices hm (l := l) (T := t))
    (Z.filterGrid B) h₁ ?_ ?_ (Z.run B P o b x hm) (fun _ _ _ => rfl)
  · intro u s hs
    obtain ⟨D,hd,_⟩ := h₂ u s hs
    exact (paint_failure hd hv hj hn hm l t).trans (finite_budget t ht)
  intro u s hs v c hc
  obtain ⟨D,hd,hgrid⟩ := h₂ u s hs
  obtain ⟨W,rfl⟩ := paint_spec hd hv hc
  simpa [filterGrid] using hgrid W

#print axioms card_supply
#print axioms success
end Menu
end KiwiLean.R412.Perturbation.Exact
