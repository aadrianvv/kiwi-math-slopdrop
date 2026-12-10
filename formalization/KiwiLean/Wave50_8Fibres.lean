module
public import KiwiLean.Wave50_8Words
public import Mathlib.Data.Fintype.Prod

/-! A two-decoder counting lemma. Each output stores one bit selecting its decoder. -/

public section
namespace KiwiLean.Wave50_8
open Function

theorem two_decoder_bound {α β γ : Type*} [Finite α] [Finite β] (k : ℕ)
    (source : α → γ) (hs : Injective source) (decode : Bool → β → γ)
    (fibres : ∀ a, ∃ f : Fin k → β, Injective f ∧
      ∀ i, ∃ b, decode b (f i) = source a) :
    k * Nat.card α ≤ 2 * Nat.card β := by
  classical
  choose f hf hc using fibres
  choose bit hbit using hc
  let pack (x : Fin k × α) : Bool × β := (bit x.2 x.1, f x.2 x.1)
  have inj : Injective pack := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    obtain ⟨hb,he⟩ : bit a i = bit b j ∧ f a i = f b j := Prod.ext_iff.mp h
    have hab := hs <| (hbit a i).symm.trans ((congrArg₂ decode hb he).trans (hbit b j))
    subst b
    exact Prod.ext (hf a he) rfl
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective pack inj

end KiwiLean.Wave50_8
