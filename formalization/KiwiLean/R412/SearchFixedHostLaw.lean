import KiwiLean.R412.SearchGeometricCoverage
import KiwiLean.R412.SearchExpectedCoins

/-! A Las Vegas theorem for the actual decoded list: every returned drawing
is certified against the true infimum, the probability of not yet having
such a drawing vanishes, and total fair-coin consumption is polynomial in
expectation. Fair-coin consumption alone is not bit-operation running time. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 150000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open PrivateGrid Filter Topology Stretch.Cone.Run Spread
variable {X V E : Type} (H : Diagram V E) [Fintype X] [DecidableEq X] [Nontrivial X]
  [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E] {G : SimpleGraph X} {g : Adj X}
  (hh : H.Whole) (hg : Represents g G) (hc : G.Connected) (o : X) (xs : List X)
  (hx : ∀ x,x∈xs) (hn : xs.length=Fintype.card X)

include hg hc hh in
theorem failed_iff_waiting :
    let h := 100*(1+Fintype.card V+Fintype.card E)^2
    let cs := atKey H h g o xs hx
    ∀ n,∀ w : Fin n → Deck.Block cs,
      (¬Deck.Scores cs g (List.finRange _) G (price h) 31 w) ↔ Deck.run cs g (List.finRange _) n w=none := by
  intro h cs n w
  constructor
  · intro bad
    exact Classical.byContradiction fun ok => bad (fixed_host_scores hg hc o xs hx hh n w ok)
  rintro hnone ⟨_,hs,_⟩
  rw [hnone] at hs
  contradiction

include hg hc hh hn in
theorem fixed_host_law :
    let h := 100*(1+Fintype.card V+Fintype.card E)^2
    let cs := atKey H h g o xs hx
    let tail := fun n => prob (fun w : Fin n → Deck.Block cs =>
      ¬Deck.Scores cs g (List.finRange _) G (price h) 31 w)
    (∀ n,tail n ≤ Fintype.card (Keys H h g o xs hx)*(7/8:ℝ)^n) ∧
      Tendsto tail atTop (𝓝 0) ∧
      (∃ t : ℝ,HasSum tail t ∧ t≤8*(((Fintype.card X+2)^(degree h))*scriptBound h:ℕ)) ∧
      ∃ (k : ℕ) (u : ℝ),HasSum (fun n => (Deck.bits cs:ℝ)*tail n) u ∧
        u≤((Fintype.card X+2)^k:ℕ) := by
  intro h cs tail
  have he : tail=(fun n => prob (fun w => Deck.run cs g (List.finRange _) n w=none)) := by
    funext n
    apply congrArg prob
    funext w
    apply propext
    exact failed_iff_waiting H hh hg hc o xs hx n w
  rw [he]
  obtain ⟨t,ht,hu⟩ := decoder_rounds H h g o xs hx hn
  obtain ⟨k,hk⟩ := expected_fair_bits h
  obtain ⟨u,hy,hb⟩ := hk H g o xs hx hn
  exact ⟨Deck.remaining cs g _,ht.summable.tendsto_atTop_zero,⟨t,ht,hu⟩,k,u,hy,hb⟩

theorem uniform_host_coin_bound {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]
    (H : Diagram V E) (hh : H.Whole) :
    let h := 100*(1+Fintype.card V+Fintype.card E)^2
    ∃ k : ℕ, ∀ {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X] {G : SimpleGraph X} {g : Adj X}
      (_hg : Represents g G) (_hc : G.Connected) (o : X) (xs : List X) (hx : ∀z,z∈xs) (_hn : xs.length=Fintype.card X),
      let cs := atKey H h g o xs hx
      ∃u : ℝ, HasSum (fun n => (Deck.bits cs:ℝ)*prob (fun w : Fin n → Deck.Block cs =>
        ¬Deck.Scores cs g (List.finRange _) G (price h) 31 w)) u ∧ u≤((Fintype.card X+2)^k:ℕ) := by
  intro h
  obtain ⟨k,hk⟩ := expected_fair_bits h
  refine ⟨k,?_⟩
  intro X fx dx nx G g hg hc o xs hx hn cs
  obtain ⟨u,ht,hb⟩:=hk H g o xs hx hn
  refine ⟨u,?_,hb⟩
  have he : (fun n=>(Deck.bits cs:ℝ)*prob (fun w : Fin n → Deck.Block cs =>
      ¬Deck.Scores cs g (List.finRange _) G (price h) 31 w)) =
      (fun n=>(Deck.bits cs:ℝ)*prob (fun w : Fin n → Deck.Block cs => Deck.run cs g (List.finRange _) n w=none)) := by
    funext j
    apply congrArg (fun v : ℝ=>(Deck.bits cs:ℝ)*v)
    apply congrArg prob
    funext w
    exact propext (failed_iff_waiting H hh hg hc o xs hx j w)
  rw [he]; exact ht

#print axioms uniform_host_coin_bound
#print axioms fixed_host_law
end KiwiLean.R412.Routing.Diagram.Search
