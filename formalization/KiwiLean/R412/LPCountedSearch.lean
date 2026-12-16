import KiwiLean.R412.LPCounted
import Mathlib.Tactic.GCongr

/-!
# R412: the nested row-test count along bisection

A query on a face adds the previous locks and one new inequality.
Its rescaling budget is bounded uniformly by that of a query with
all m+1 extra inequalities present. The instrumented bisection
performs the same tests and recovers exactly the same rational.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP
open Rescale

def countedLeft (d : ℚ → Bool × ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | j+1 =>
    let p := countedLeft d j
    let r := d (dyad (p.1+2) j)
    (if r.1 then 2*p.1 else 2*p.1+4,p.2+r.2)

lemma countedLeft_spec {d : ℚ → Bool × ℕ} {e : ℚ → Bool} {C : ℕ}
    (h : ∀ q, (d q).1 = e q ∧ (d q).2 ≤ C) (k : ℕ) :
    (countedLeft d k).1 = left e k ∧ (countedLeft d k).2 ≤ k*C := by
  induction k with
  | zero => simp [countedLeft,left]
  | succ k ih =>
    rw [countedLeft,left]
    simp only [ih.1,(h _).1,Nat.succ_mul]
    exact ⟨trivial,Nat.add_le_add ih.2 (h _).2⟩

lemma testCount_mono {n ℓ n' ℓ' : ℕ} (hn : n ≤ n') (hl : ℓ ≤ ℓ') (m s : ℕ) :
    testCount m n ℓ s ≤ testCount m n' ℓ' s := by
  unfold testCount innerCount outerCount rounds passes rowCount budget slackBits vertexBits
  gcongr

def lineCount (m n ℓ s : ℕ) :=
  depth (valueBits m n s) * testCount m (n+(m+1)) (ℓ+(m+1)) (queryBits m n s)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def countedTest (P : System ι m) (o : List ι) (s : ℕ) (r : Locks m) (c : Point m) (q : ℚ) :=
  let a := (c,unscale m s q) :: r
  countedDecision (locked P a) (indices o a) (queryBits m (Fintype.card ι) s)

def countedMin (P : System ι m) (o : List ι) (s : ℕ) (r : Locks m) (c : Point m) :=
  let B := valueBits m (Fintype.card ι) s
  let j := depth B
  let z := countedLeft (countedTest P o s r c) j
  (unscale m s (recover B (dyad z.1 j) (dyad (z.1+4) j)),z.2)

variable {o : List ι} {r : Locks m}

lemma countedTest_spec (ho : ∀ i, i ∈ o) (hr : r.length ≤ m)
    (P : System ι m) (s : ℕ) (c : Point m) (q : ℚ) :
    (countedTest P o s r c q).1 = test P o s r c q ∧
    (countedTest P o s r c q).2 ≤
      testCount m (Fintype.card ι+(m+1)) (o.length+(m+1)) (queryBits m (Fintype.card ι) s) := by
  let a := (c,unscale m s q)::r
  have hh := countedDecision_spec (indices_cover ho a) (locked P a) (queryBits m (Fintype.card ι) s)
  refine ⟨hh.1,hh.2.trans (testCount_mono ?_ ?_ _ _)⟩
  · simp [a,hr]
  simp [indices,a,hr]

theorem countedMin_spec (ho : ∀ i, i ∈ o) (hr : r.length ≤ m)
    (P : System ι m) (s : ℕ) (c : Point m) :
    (countedMin P o s r c).1 = minimize P o s r c ∧
    (countedMin P o s r c).2 ≤ lineCount m (Fintype.card ι) o.length s := by
  have hh := countedLeft_spec (countedTest_spec ho hr P s c) (depth (valueBits m (Fintype.card ι) s))
  refine ⟨?_,hh.2⟩
  simp only [countedMin,minimize,exactValue,hh.1]

#print axioms countedMin_spec
end KiwiLean.R412.Adaptive.ExactLP
