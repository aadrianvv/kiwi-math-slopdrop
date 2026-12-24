import KiwiLean.R412.SearchDecodedDeck
import KiwiLean.R412.SearchPrintedCoins

/-! Fair bits drawn by the full filtered deck, including unsuccessful
candidates and repeated rounds. Their expectation is not the whole bit time. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 150000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Stretch.Cone.Run PrivateGrid
variable {X V E : Type} (H : Diagram V E) (h : ℕ) [Fintype X] [DecidableEq X] (g : Adj X)
  (o : X) (xs : List X) (hx : ∀ x,x ∈ xs)

private theorem program_words {k : ℕ}
    (hb : ∀ {V E X : Type} (H : Diagram V E) [Fintype X] [DecidableEq X] {b : Shape h}
      [Nonempty b.Cells] {g : Adj X} {xs : List X} {c : b.Clues X} {D : ℕ}
      (w : b.PreparedRow g xs c D) (p : Placement H b) (scr : b.Script) (o : X)
      (hx : ∀ x,x ∈ xs), (w.toCode p scr o hx).words ≤ (Fintype.card X+2)^k)
    (u : Input h X) {C : Code X H} (hu : program g o xs hx u=some C) :
    C.words ≤ (Fintype.card X+2)^k := by
  unfold program at hu
  cases h₁ : placementBook H u.1.2.1 with
  | none => simp [h₁] at hu
  | some p =>
    by_cases h₂ : Nonempty u.1.2.1.Cells
    · let _ := h₂
      cases h₃ : u.1.2.1.prepareRow g xs u.1.2.2 u.1.1.val with
      | none => simp [h₁,h₂,h₃] at hu
      | some w =>
        have he : w.toCode p u.2 o hx=C := by simpa [h₁,h₂,h₃] using hu
        exact he ▸ hb H w p u.2 o hx
    simp [h₁,h₂] at hu

theorem decoded_words (h : ℕ) : ∃ k : ℕ, ∀ {X V E : Type} (H : Diagram V E)
    [Fintype X] [DecidableEq X] (g : Adj X) (o : X) (xs : List X) (hx : ∀ x,x ∈ xs)
    (i : Keys H h g o xs hx), (atKey H h g o xs hx i).words ≤ (Fintype.card X+2)^k := by
  obtain ⟨k,hk⟩ := bits_in_one_trial h
  refine ⟨k,?_⟩
  intro X V E H fi de g o xs hx i
  have hh : atKey H h g o xs hx i ∈ programs H h g o xs hx := List.get_mem _ _
  obtain ⟨u,_,hu⟩ := List.mem_filterMap.mp hh
  exact program_words H h g o xs hx hk u hu

theorem deck_bits (h : ℕ) : ∃ K : ℕ, ∀ {X V E : Type} (H : Diagram V E)
    [Fintype X] [DecidableEq X] (g : Adj X) (o : X) (xs : List X) (hx : ∀ x,x ∈ xs)
    (_hn : xs.length=Fintype.card X),
    Deck.bits (atKey H h g o xs hx) ≤ (Fintype.card X+2)^K := by
  obtain ⟨k,hk⟩ := decoded_words h
  obtain ⟨j,hj⟩ := Growth.const (r := (id : ℕ → ℕ)) (scriptBound h)
  refine ⟨(degree h+j)+k,?_⟩
  intro X V E H fi de g o xs hx hn
  let n := Fintype.card X
  let cs := atKey H h g o xs hx
  calc
    Deck.bits cs ≤ ∑ _ : Keys H h g o xs hx,(n+2)^k := sum_le_sum fun i _ => hk H g o xs hx i
    _ = Fintype.card (Keys H h g o xs hx)*(n+2)^k := by simp
    _ ≤ (((n+2)^(degree h))*((n+2)^j))*(n+2)^k :=
      Nat.mul_le_mul_right _ ((programs_count H h g o xs hx hn).trans (Nat.mul_le_mul_left _ (hj n)))
    _ = (n+2)^((degree h+j)+k) := by rw [pow_add,pow_add]

theorem expected_fair_bits (h : ℕ) : ∃ K : ℕ, ∀ {X V E : Type} (H : Diagram V E)
    [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] (g : Adj X) (o : X)
    (xs : List X) (hx : ∀ x,x ∈ xs) (_hn : xs.length=Fintype.card X),
    let cs := atKey H h g o xs hx
    ∃ t : ℝ, HasSum (fun n => (Deck.bits cs:ℝ)*prob (fun w => Deck.run cs g (List.finRange _) n w=none)) t ∧
      t ≤ ((Fintype.card X+2)^K:ℕ) := by
  obtain ⟨a,ha⟩ := deck_bits h
  obtain ⟨j,hj⟩ := Growth.const (r := (id : ℕ → ℕ)) (scriptBound h)
  obtain ⟨d,hd⟩ := Growth.const (r := (id : ℕ → ℕ)) 8
  refine ⟨a+(d+(degree h+j)),?_⟩
  intro X V E H fx dx fe de g o xs hx hn cs
  let n := Fintype.card X
  obtain ⟨t,ht,hu⟩ := decoder_rounds H h g o xs hx hn
  refine ⟨(Deck.bits cs:ℝ)*t,ht.mul_left _,?_⟩
  have hc : Deck.bits cs ≤ (n+2)^a := ha H g o xs hx hn
  have hcnt : 8*(((n+2)^(degree h))*(scriptBound h)) ≤ (n+2)^(d+(degree h+j)) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (hd n) (Nat.mul_le_mul_left _ (hj n))
  have hpos : (0:ℝ) ≤ t := ht.nonneg fun _ => prob_nonneg _
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,pow_add]
  apply mul_le_mul (by exact_mod_cast hc) (hu.trans (by exact_mod_cast hcnt)) hpos (by positivity)

#print axioms deck_bits
#print axioms expected_fair_bits
end KiwiLean.R412.Routing.Diagram.Search
