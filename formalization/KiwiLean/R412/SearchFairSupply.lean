import KiwiLean.R412.SearchRawFairWords
import KiwiLean.R412.GuessSearch

/-! All leaves of the actual random supply are independent Boolean fields,
with original labels, vertex/cell/level order and rejection trials unchanged.
No enormous enumeration of possible Word values or complete tapes is used. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 150000
noncomputable section
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts Shifts.Exact Perturbation Perturbation.Exact PrivateGrid
abbrev RawBatchTape (X : Type) (M T : ℕ) := Fin T→Fin M→X→CoinField (M+5)
def batchEquiv (X : Type) (M T : ℕ) : RawBatchTape X M T ≃ Shifts.Exact.Tape X M T :=
  repeatField (repeatField (repeatField (fieldEquiv (M+5)) X) (Fin M)) (Fin T)

abbrev RawDeal (X : Type) (M T : ℕ) :=
  (Option (Cell X M) → RawBatchTape X M T) × RawBatchTape X M T
def dealEquiv (X : Type) (M T : ℕ) : RawDeal X M T ≃ Kit.Deal X M T :=
  (repeatField (batchEquiv X M T) (Option (Cell X M))).prodCongr (batchEquiv X M T)

abbrev RawClock (X : Type) [Fintype X] (M N m T : ℕ) :=
  Fin (Adaptive.outer m (Adaptive.cutBound N (Fintype.card X)))→Fin (N+1)→RawDeal X M T
def clockEquiv (X : Type) [Fintype X] (M N m T : ℕ) :
    RawClock X M N m T ≃ RandomClock.Tape X M N m T :=
  repeatField (repeatField (dealEquiv X M T) (Fin (N+1))) _

abbrev RawSupply (X E : Type) [Fintype X] (M N m l w T t : ℕ) :=
  RawClock X M N m T × (Fin (l+4)→RawBatchTape X M t) × (Slots X E l M→CoinField w)
def supplyEquiv (X E : Type) [Fintype X] (M N m l w T t : ℕ) :
    RawSupply X E M N m l w T t ≃ Supply X E M N m l (2^w) T t :=
  (clockEquiv X M N m T).prodCongr ((repeatField (batchEquiv X M t) (Fin (l+4))).prodCongr
    (repeatField (fieldEquiv w) (Slots X E l M)))

variable {V V₀ E₀ : Type} {H : Routing.Diagram V₀ E₀}
abbrev CodeFields (C : Routing.Code V H) := RawSupply C.X C.E (4096*C.j) C.N C.m C.l C.w C.steps (2*(C.l+4))
def codesEquiv (C : Routing.Code V H) : CodeFields C ≃ C.Tape := supplyEquiv .. 

theorem code_probability (C : Routing.Code V H) (p : C.Tape→Prop) :
    prob (fun w : CodeFields C=>p (codesEquiv C w))=prob p := prob_transport (codesEquiv C) p

theorem code_card (C : Routing.Code V H) : Fintype.card (CodeFields C)=2^C.words :=
  (Fintype.card_congr (codesEquiv C)).trans C.cardinal

#print axioms code_probability
#print axioms code_card
end KiwiLean.R412.BitWork
