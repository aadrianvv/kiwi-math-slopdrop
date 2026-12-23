import KiwiLean.R412.SearchFixedHostLaw

/-! The only input here is a row-major Boolean graph matrix. Its vertex
names, list, starting vertex, distortion guesses, scripts, LPs, random
blocks and final verifier are constructed, rather than supplied as
program advice. The graph in the theorem is only its specification. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 100000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Stretch.Cone.Run PrivateGrid Spread Filter Topology
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]
    (H : Diagram V E)

def inputAdj (n : ℕ) (bits : List Bool) (x y : Fin n) : Bool := bits[x.val*n+y.val]?.getD false
def hostBudget := 100*(1+Fintype.card V+Fintype.card E)^2

abbrev onMatrix (n : ℕ) (bits : List Bool) :=
  atKey H (hostBudget (V:=V) (E:=E)) (inputAdj (n+2) bits) 0 (List.finRange (n+2)) List.mem_finRange

theorem matrix_outputs (whole : H.Whole) (n : ℕ) (bits : List Bool)
    (G : SimpleGraph (Fin (n+2))) (hg : Represents (inputAdj (n+2) bits) G) (hc : G.Connected) :
    let cs:=onMatrix H n bits
    ∀ t,∀ w : Fin t→Deck.Block cs,Deck.run cs (inputAdj (n+2) bits) (List.finRange _) t w≠none →
      ∃p,Deck.run cs (inputAdj (n+2) bits) (List.finRange _) t w=some (some p) ∧
        p.1.Valid H G p.2 ∧ H.Admits G p.2 ∧ H.optimum G≤(p.2:ℝ) ∧
        (p.2:ℝ)≤2*price (hostBudget (V:=V) (E:=E))*H.optimum G*Real.log (2*((n+2:ℕ):ℝ))^31 := by
  intro cs t w hw
  have H' := fixed_host_scores hg hc 0 (List.finRange (n+2)) List.mem_finRange whole t w hw
  simpa only [Deck.Scores,cs,onMatrix,hostBudget,Fintype.card_fin] using H'

theorem matrix_coin_law (whole : H.Whole) :
    ∃ k : ℕ,∀ n (bits : List Bool) (G : SimpleGraph (Fin (n+2)))
      (_ : Represents (inputAdj (n+2) bits) G) (_ : G.Connected),
      let cs:=onMatrix H n bits
      ∃z : ℝ,HasSum (fun t=>(Deck.bits cs:ℝ)*prob (fun w : Fin t→Deck.Block cs=>
        ¬Deck.Scores cs (inputAdj (n+2) bits) (List.finRange _) G (price (hostBudget (V:=V) (E:=E))) 31 w)) z ∧
        z≤(((n+2)+2)^k:ℕ) := by
  obtain ⟨k,hk⟩:=uniform_host_coin_bound H whole
  refine ⟨k,?_⟩
  intro n bits G hg hc cs
  obtain ⟨u,ht,hb⟩:=hk hg hc 0 (List.finRange _) List.mem_finRange (by simp)
  refine ⟨u,ht,?_⟩
  simpa only [Fintype.card_fin] using hb

#print axioms matrix_outputs
#print axioms matrix_coin_law
end KiwiLean.R412.Routing.Diagram.Search
