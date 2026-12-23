import KiwiLean.R412.TileSchedule
import KiwiLean.R412.GuessResources
import KiwiLean.R412.SheetSize

/-! # The LP schema scales with the source size, not merely with itself
For a fixed topology budget `h`, `cols` and `rows` below are explicit finite
polynomials in the *original* source size. The right-hand sides bound the
actual `Sheet` matrix of the compiled physical plot, with its concrete `n'²`
forest and its BFS sites. No estimate of the LP dimension is assumed. These
dimension bounds are not by themselves a bit-time estimate for the solver.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 3072
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Schema
open Adaptive Spread

def augmented (h n : ℕ) := n+h
def labels (h n : ℕ) := (2*h*augmented h n)*((augmented h n)^2)*augmented h n
def generations (h n : ℕ) := (4096*(directions h+1)^2)*(2*augmented h n)

def cols (h n : ℕ) :=
  let x := augmented h n
  let q := labels h n
  let N := generations h n
  packSize x q N + (N+1)*(h*rulerSize x q (2*x))

def rows (h n : ℕ) :=
  let x := augmented h n
  let q := labels h n
  let N := generations h n
  rowSize x q N (cols h n) + (N+1)*(h*rulerRows x q (2*x) + x*(x*(2*h+1)))

private theorem pack_mono {a b c d e f : ℕ} (h₁ : a ≤ b) (h₂ : c ≤ d) (h₃ : e ≤ f) :
    packSize a c e ≤ packSize b d f := by unfold packSize coreSize; gcongr

private theorem row_mono {a b c d e f p q : ℕ} (h₁ : a ≤ b) (h₂ : c ≤ d) (h₃ : e ≤ f)
    (h₄ : p ≤ q) : rowSize a c e p ≤ rowSize b d f q := by dsimp only [rowSize]; gcongr

private theorem ruler_mono {a b c d e f : ℕ} (h₁ : a ≤ b) (h₂ : c ≤ d) (h₃ : e ≤ f) :
    rulerSize a c e ≤ rulerSize b d f := by unfold rulerSize; gcongr

private theorem rrows_mono {a b c d e f : ℕ} (h₁ : a ≤ b) (h₂ : c ≤ d) (h₃ : e ≤ f) :
    rulerRows a c e ≤ rulerRows b d f := by dsimp only [rulerRows]; gcongr

private theorem sum_bound {E : Type*} [Fintype E] {f : E → ℕ} {a s : ℕ}
    (he : Fintype.card E ≤ a) (hf : ∀ e, f e ≤ s) : (∑ e, f e) ≤ a*s := by
  calc
    _ ≤ ∑ _e : E, s := sum_le_sum fun e _ => hf e
    _ = Fintype.card E * s := by simp
    _ ≤ a*s := Nat.mul_le_mul_right _ he

/-- A direct cardinality estimate for every sparse row/column index. -/
theorem matrix_le {X I B L E : Type*} [Fintype X] [Fintype I] [Fintype E] [Fintype L]
    {N n h : ℕ} (S : Sheet X I B L E N)
    (hx : Fintype.card X ≤ augmented h n) (hq : Fintype.card I ≤ labels h n)
    (he : Fintype.card E ≤ h) (hl : Fintype.card L ≤ 2*h) (hs : ∀ e, S.steps e ≤ 2*augmented h n)
    (hn : N ≤ generations h n) : S.size ≤ cols h n ∧ S.height S.size ≤ rows h n := by
  have hcol : S.size ≤ cols h n := Nat.add_le_add (pack_mono hx hq hn)
    (Nat.mul_le_mul (Nat.succ_le_succ hn) (sum_bound he fun e => ruler_mono hx hq (hs e)))
  exact ⟨hcol,Nat.add_le_add (row_mono hx hq hn hcol)
    (Nat.mul_le_mul (Nat.succ_le_succ hn) (Nat.add_le_add
      (sum_bound he fun e => rrows_mono hx hq (hs e))
      (Nat.mul_le_mul hx (Nat.mul_le_mul hx (Nat.succ_le_succ hl)))))⟩

-- Polynomial closure in n. The host-dependent constants are literal values;
-- no exponential dependence on a source-dependent parameter is folded in.
local macro "schema_poly" : tactic => `(tactic|
  repeat' first | exact Growth.self id | exact Growth.const _ | apply Growth.add
                | apply Growth.mul | apply Growth.pow)

theorem dimensions_polynomial (h : ℕ) : Growth id (cols h) ∧ Growth id (rows h) := by
  constructor
  · change Growth id (fun n => cols h n)
    simp only [cols,augmented,labels,generations,packSize,coreSize,rulerSize]
    schema_poly
  · change Growth id (fun n => rows h n)
    simp only [rows,cols,augmented,labels,generations,packSize,coreSize,rulerSize,rulerRows,rowSize]
    schema_poly

end KiwiLean.R412.Routing.Diagram.Search.Schema

#print axioms KiwiLean.R412.Routing.Diagram.Search.Schema.dimensions_polynomial
