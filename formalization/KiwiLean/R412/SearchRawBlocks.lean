import KiwiLean.R412.SearchFairSupply
import KiwiLean.R412.SearchFixedHostLaw

/-! A draw of an entire search block is a product of the actual independent
Boolean fields. The forward conversion reads every field little endian at
its prescribed location; the inverse exists only to transport probabilities. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 150000
noncomputable section
namespace KiwiLean.R412.BitWork
open Routing PrivateGrid
variable {X V E I : Type} {H : Diagram V E}
abbrev RawBlock (C : I→Code X H) := ∀i,CodeFields (C i)
def blockEquiv (C : I→Code X H) : RawBlock C ≃ Deck.Block C := Equiv.piCongrRight (fun i=>codesEquiv (C i))
def histEquiv (C : I→Code X H) (n : ℕ) : (Fin n→RawBlock C) ≃ (Fin n→Deck.Block C) :=
  repeatField (blockEquiv C) (Fin n)

theorem read_field (C : I→Code X H) (n : ℕ) (u : Fin n→RawBlock C) (j : Fin n) (i : I) :
    histEquiv C n u j i=codesEquiv (C i) (u j i) := rfl

theorem raw_block_card [Fintype I] [DecidableEq I] (C : I→Code X H) :
    Fintype.card (RawBlock C)=2^(Deck.bits C) := (Fintype.card_congr (blockEquiv C)).trans (Deck.cardinal C)

theorem raw_law [Fintype I] [DecidableEq I] (C : I→Code X H) (n : ℕ) (P : (Fin n→Deck.Block C)→Prop) :
    prob (fun u : Fin n→RawBlock C=>P (histEquiv C n u))=prob P := prob_transport (histEquiv C n) P

open Diagram.Search Stretch.Cone.Run Routing.Spread
theorem raw_host_scores {V E X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]
    (H : Diagram V E) (hh : H.Whole) {G : SimpleGraph X} {g : Adj X} (hg : Represents g G) (hc : G.Connected)
    (o : X) (xs : List X) (hx : ∀x,x∈xs) :
    let h:=100*(1+Fintype.card V+Fintype.card E)^2
    let cs:=atKey H h g o xs hx
    ∀ n,∀u : Fin n→RawBlock cs,
      Deck.run cs g (List.finRange _) n (histEquiv cs n u)≠none →
        Deck.Scores cs g (List.finRange _) G (price h) 31 (histEquiv cs n u) := by
  intro h cs n u
  exact fixed_host_scores hg hc o xs hx hh n _

theorem raw_host_coins {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]
    (H : Diagram V E) (hh : H.Whole) :
    let h:=100*(1+Fintype.card V+Fintype.card E)^2
    ∃ k : ℕ,∀ {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X] {G : SimpleGraph X} {g : Adj X}
      (_ : Represents g G) (_ : G.Connected) (o : X) (xs : List X) (hx : ∀x,x∈xs) (_ : xs.length=Fintype.card X),
      let cs:=atKey H h g o xs hx
      ∃u:ℝ, HasSum (fun n=>(Deck.bits cs:ℝ)*prob (fun a : Fin n→RawBlock cs=>
        ¬Deck.Scores cs g (List.finRange _) G (price h) 31 (histEquiv cs n a))) u ∧ u≤((Fintype.card X+2)^k:ℕ) := by
  intro h
  obtain ⟨k,K⟩:=uniform_host_coin_bound H hh
  refine ⟨k,?_⟩
  intro X fx dx nx G g hg hc o xs hx hn cs
  obtain ⟨u,T,B⟩:=K hg hc o xs hx hn
  refine ⟨u,?_,B⟩
  have E (n) := raw_law cs n (fun a : Fin n→Deck.Block cs=>
    ¬Deck.Scores cs g (List.finRange _) G (price h) 31 a)
  have F : (fun n=>(Deck.bits cs:ℝ)*prob (fun a : Fin n→RawBlock cs=>
      ¬Deck.Scores cs g (List.finRange _) G (price h) 31 (histEquiv cs n a))) =
    (fun n=>(Deck.bits cs:ℝ)*prob (fun a : Fin n→Deck.Block cs=>
      ¬Deck.Scores cs g (List.finRange _) G (price h) 31 a)) :=
    funext fun n=>congrArg (fun q : ℝ=>(Deck.bits cs:ℝ)*q) (E n)
  rw [F]; exact T

#print axioms raw_block_card
#print axioms raw_host_scores
#print axioms raw_host_coins
end KiwiLean.R412.BitWork
