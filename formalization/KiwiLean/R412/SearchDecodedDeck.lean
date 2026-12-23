import KiwiLean.R412.SearchRawDeck
import KiwiLean.R412.GuessApproximation

/-! No oracle deck as parameter: indices are exactly positions in the
list returned by the input decoder. Rejected rows are dropped, accepted
rows with repeated printed programs may keep separate tapes. The full
stock has polynomial size even before this filtering, which also gives
a polynomial expected number of complete rounds on every source. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open Finset
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Stretch.Cone.Run PrivateGrid
variable {X V E : Type} (H : Diagram V E) (h : ℕ) [Fintype X] [DecidableEq X] (g : Adj X)
  (o : X) (xs : List X) (hx : ∀ x,x ∈ xs)

def programs : List (Code X H) :=
  (pages ((Executable.stock h).serial o xs)).filterMap (program (H₀ := H) g o xs hx)

abbrev Keys := Fin (programs H h g o xs hx).length
def atKey (k : Keys H h g o xs hx) : Code X H := (programs H h g o xs hx).get k

private theorem filtered_size {X : Type} {Y : Type 1} (f : X → Option Y) (xs : List X) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih => cases h : f a with
    | none => simpa [List.filterMap_cons,h] using ih.trans (Nat.le_succ t.length)
    | some b => simpa [List.filterMap_cons,h] using Nat.succ_le_succ ih

theorem programs_count (hn : xs.length=Fintype.card X) :
    Fintype.card (Keys H h g o xs hx) ≤ ((Fintype.card X+2)^(degree h))*scriptBound h := by
  rw [Fintype.card_fin]
  exact (filtered_size _ _).trans (stock_and_scripts o xs hx hn).2

theorem emit_index (u : Input h X) (c : Code X H) (hu : program g o xs hx u=some c) :
    ∃ k : Keys H h g o xs hx, atKey H h g o xs hx k=c := by
  have hh : u ∈ pages ((Executable.stock h).serial o xs) :=
    pages_complete _ _ ((Executable.stock h).complete o xs hx _) _
  have mem : c ∈ programs H h g o xs hx := List.mem_filterMap.mpr ⟨u,hh,hu⟩
  exact List.mem_iff_get.mp mem

variable [Fintype E] [DecidableEq E]

theorem decoder_rounds (hn : xs.length=Fintype.card X) :
    let cs := atKey H h g o xs hx
    ∃ t : ℝ, HasSum (fun n => prob (fun w => Deck.run cs g (List.finRange _) n w=none)) t ∧
      t ≤ 8*(((Fintype.card X+2)^(degree h))*scriptBound h : ℕ) := by
  intro cs
  obtain ⟨t,ht,hr⟩ := Deck.expected cs g (List.finRange _)
  refine ⟨t,ht,hr.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr <| programs_count H h g o xs hx hn) (by norm_num)

theorem decoder_scores [Fintype V] [Nontrivial X] [Nonempty E]
    {G : SimpleGraph X} (whole : H.Whole) (hg : Represents g G) (hc : G.Connected)
    (A : ℝ) (hk : 0 ≤ A) (p : ℕ)
    (geometric : ∀ d : ℕ,1 ≤ d → d ≤ 4*Fintype.card X → H.Scaled G d →
      ∃ (u : Input h X) (c : Code X H),program g o xs hx u=some c ∧
        c.Wins g (A*(d:ℝ)*Real.log (2*(Fintype.card X:ℝ))^p)) :
    let cs := atKey H h g o xs hx
    ∀ n,∀ w : Fin n → Deck.Block cs,Deck.run cs g (List.finRange _) n w≠none →
      Deck.Scores cs g (List.finRange _) G A p w := by
  intro cs n w hw
  apply Deck.approximation cs g _ hk whole hg hc _ hw
  intro d hd hu geom
  obtain ⟨i,c,hi,win⟩ := geometric d hd hu geom
  obtain ⟨k,hk⟩ := emit_index H h g o xs hx i c hi
  refine ⟨k,List.mem_finRange k,?_⟩
  change (atKey H h g o xs hx k).Wins _ _
  rwa [hk]

#print axioms decoder_rounds
#print axioms decoder_scores
end KiwiLean.R412.Routing.Diagram.Search
