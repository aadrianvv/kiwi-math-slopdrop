import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation

/-! MathOverflow 491249. Two convex, edge-connected boards have equal ordered
row and column projections and distinct ordinary rook polynomials. -/
namespace KiwiLean.Wave34_8

abbrev Board (m n : ℕ) := Fin m → Fin n → Bool
abbrev Cell (m n : ℕ) := Fin m × Fin n

variable {m n : ℕ}

def horizontal (B : Board m n) (i : Fin m) := (Finset.univ.filter fun j => B i j).card
def vertical (B : Board m n) (j : Fin n) := (Finset.univ.filter fun i => B i j).card

def Convex (B : Board m n) :=
  (∀ i a b c, a ≤ b → b ≤ c → B i a → B i c → B i b) ∧
  (∀ j a b c, a ≤ b → b ≤ c → B a j → B c j → B b j)

def Adjacent (B : Board m n) (p q : Cell m n) : Prop :=
  B p.1 p.2 ∧ B q.1 q.2 ∧
    (p.1.val - q.1.val) + (q.1.val - p.1.val) + (p.2.val - q.2.val) + (q.2.val - p.2.val) = 1

def Connected (B : Board m n) :=
  ∃ root : Cell m n, B root.1 root.2 ∧ ∀ p : Cell m n, B p.1 p.2 →
    Relation.ReflTransGen (Adjacent B) root p

/-- Each row contains either no rook or one rook in the specified column. -/
def rookCount (B : Board m n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin m → Option (Fin n) =>
    (Finset.univ.filter (fun i => (p i).isSome)).card = k ∧
    (∀ i j, p i = some j → B i j) ∧
    (∀ i l j, p i = some j → p l = some j → i = l)).card

noncomputable def rookPolynomial (B : Board m n) : Polynomial ℕ :=
  ∑ k ∈ Finset.range (m+1), Polynomial.monomial k (rookCount B k)

private theorem coeff_rook (B : Board m n) {k : ℕ} (hk : k ≤ m) :
    (rookPolynomial B).coeff k = rookCount B k := by
  classical
  simp [rookPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]

private def A : Board 3 5 := fun i j =>
  if i = 0 then decide (2 ≤ j.val) else if i = 1 then decide (j.val < 4) else decide (j.val < 2)

private def B : Board 3 5 := fun i j =>
  if i = 0 then decide (j.val < 3) else if i = 1 then decide (j.val < 4) else decide (3 ≤ j.val)

private def root : Cell 3 5 := (1,2)

/-- Move toward the middle row when possible, otherwise toward column 2. -/
private def step (D : Board 3 5) (p : Cell 3 5) : Cell 3 5 :=
  if p.1 ≠ 1 ∧ D 1 p.2 then (1,p.2) else
  if p.2 < 2 then (p.1,p.2+1) else if 2 < p.2 then (p.1,p.2-1) else p

private def route (D : Board 3 5) : ℕ → Cell 3 5 → Cell 3 5
  | 0, p => p
  | k+1, p => route D k (step D p)

private theorem connected_of_route (D : Board 3 5) (hr : D root.1 root.2)
    (localStep : ∀ p : Cell 3 5, D p.1 p.2 →
      step D p = p ∨ Adjacent D (step D p) p)
    (finish : ∀ p : Cell 3 5, D p.1 p.2 → route D 5 p = root) : Connected D := by
  have path (k : ℕ) (p : Cell 3 5) (hp : D p.1 p.2) :
      Relation.ReflTransGen (Adjacent D) (route D k p) p := by
    induction k generalizing p with
    | zero => exact .refl
    | succ k ih =>
      change Relation.ReflTransGen _ (route D k (step D p)) p
      rcases localStep p hp with h | h
      · rw [h]; exact ih p hp
      · exact (ih _ h.1).tail h
  refine ⟨root,hr,fun p hp => ?_⟩
  simpa only [finish p hp] using path 5 p hp

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- Ordered projections cannot determine the polynomial, already for 3×5 boards. -/
theorem projection_counterexample :
    ∃ D E : Board 3 5, Convex D ∧ Connected D ∧ Convex E ∧ Connected E ∧
      horizontal D = horizontal E ∧ vertical D = vertical E ∧
      (rookPolynomial D).coeff 3 = 14 ∧ (rookPolynomial E).coeff 3 = 15 ∧
      rookPolynomial D ≠ rookPolynomial E := by
  have ca : Convex A := by unfold Convex; decide +kernel
  have cb : Convex B := by unfold Convex; decide +kernel
  have pa : Connected A := by apply connected_of_route <;> (try unfold Adjacent) <;> decide +kernel
  have pb : Connected B := by apply connected_of_route <;> (try unfold Adjacent) <;> decide +kernel
  have a : (rookPolynomial A).coeff 3 = 14 := (coeff_rook A (by decide)).trans (by decide +kernel)
  have b : (rookPolynomial B).coeff 3 = 15 := (coeff_rook B (by decide)).trans (by decide +kernel)
  refine ⟨A,B,ca,pa,cb,pb,funext (by decide +kernel), funext (by decide +kernel),a,b,?_⟩
  intro h
  rw [h,b] at a
  contradiction

#print axioms projection_counterexample

end KiwiLean.Wave34_8
