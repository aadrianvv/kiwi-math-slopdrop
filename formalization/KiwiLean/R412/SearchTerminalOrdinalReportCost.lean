import KiwiLean.R412.SearchTerminalOrdinalReport

/-! Uniform caps for the actual renamed report words and paint. The scan
fee includes both ordinal accesses, the literal page query and, for
numeric fields, canonical normalization of the returned rational. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter Perturbation.Exact Bump.Exact
open Adaptive
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

def ordinalFetchFee (d k : ℕ) := (3*d+2)*(k+1)+k+3
def ordinalLocateFee (d k : ℕ) := 1+d*(k+4)+3

theorem ordinalPaint_fee {l M : ℕ} (xs : FinBook X) (w : ℕ) (rows : List (Fin (l+4)×SplitRows X M))
    (root : X) (cmp : Fin (l+4)→Fin (l+4)→Bool×ℕ) (tag : Fin M×X→Fin M×X→Bool×ℕ)
    (j : Fin (l+4)) (i : Fin M) (x : xs.Id) (L : ℕ)
    (hb : ∀ a,(paintCell rows root cmp tag j i a).2≤L) :
    (ordinalPaint xs w rows root cmp tag j i x).2≤
      ordinalFetchFee xs.data.length w+L+ordinalLocateFee xs.data.length w+3 := by
  have P:=(xs.fetch_spec w x).2
  have Q:=hb (xs.fetch w x).1
  have T:=(xs.locate_spec w (paintCell rows root cmp tag j i (xs.fetch w x).1).1).2
  unfold ordinalPaint ordinalFetchFee ordinalLocateFee
  dsimp only
  omega

theorem ordinalPaid₂_width {A B : Type} [DecidableEq A] [DecidableEq B] (a : FinBook A) (b : FinBook B)
    (w W : ℕ) (f : A→B→Fraction×ℕ) (h : ∀ i j,(f i j).1.width≤W) (i : a.Id) (j : b.Id) :
    (ordinalPaid₂ a b w f i j).1.width≤W := by
  rw [ordinalPaid₂_value];exact h _ _

theorem ordinalPaid₁_width {A : Type} [DecidableEq A] (a : FinBook A)
    (w W : ℕ) (f : A→Fraction×ℕ) (h : ∀ i,(f i).1.width≤W) (i : a.Id) :
    (ordinalPaid₁ a w f i).1.width≤W := by
  rw [ordinalPaid₁_value];exact h _

theorem normalizedOrdinal₂_work {A B : Type} [DecidableEq A] [DecidableEq B] (a : FinBook A) (b : FinBook B)
    (w W K : ℕ) (f : A→B→Fraction×ℕ) (hw : ∀ i j,(f i j).1.width≤W)
    (hk : ∀ i j,(f i j).2≤K) (i : a.Id) (j : b.Id) :
    PaidBound (W+1) (ordinalFetchFee a.data.length w+ordinalFetchFee b.data.length w+K+3+invBill W+3)
      (normalizedRead (ordinalPaid₂ a b w f i j)) :=
  normalizedRead_fee _ W _ (ordinalPaid₂_width a b w W f hw i j)
    (show (ordinalPaid₂ a b w f i j).2≤ordinalFetchFee a.data.length w+ordinalFetchFee b.data.length w+K+3 from
      by have h:=ordinalPaid₂_fee a b w K f hk i j;unfold ordinalFetchFee;omega)

theorem normalizedOrdinal₁_work {A : Type} [DecidableEq A] (a : FinBook A)
    (w W K : ℕ) (f : A→Fraction×ℕ) (hw : ∀ i,(f i).1.width≤W)
    (hk : ∀ i,(f i).2≤K) (i : a.Id) :
    PaidBound (W+1) (ordinalFetchFee a.data.length w+K+2+invBill W+3)
      (normalizedRead (ordinalPaid₁ a w f i)) :=
  normalizedRead_fee _ W _ (ordinalPaid₁_width a w W f hw i)
    (show (ordinalPaid₁ a w f i).2≤ordinalFetchFee a.data.length w+K+2 from
      by have h:=ordinalPaid₁_fee a w K f hk i;unfold ordinalFetchFee;omega)

#print axioms ordinalPaint_fee
#print axioms normalizedOrdinal₂_work
#print axioms normalizedOrdinal₁_work
end KiwiLean.R412.BitWork
