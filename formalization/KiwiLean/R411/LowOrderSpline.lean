import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fin.Fin2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact low-order spline witnesses for Karlin's endpoint problem (R411)

The nine triples are those in section 7 of the manuscript and its exact Python replay.
Sound kernel reduction, not native evaluation, checks the rational comparisons and
the normalized Bernstein controls. These are components of the finite residual check;
no Sobolev comparison principle or conclusion about the other pairs is assumed.
-/

namespace KiwiLean.R411.Spline

/-- All knots are integers in millionths. -/
def knots : Fin 9 → ℤ × ℤ × ℤ
  | 0 => (1036410,1275793,1356731)
  | 1 => (979369,1175471,1240596)
  | 2 => (933372,1098239,1152236)
  | 3 => (895568,1037044,1082871)
  | 4 => (863985,987409,1027029)
  | 5 => (837217,946358,981133)
  | 6 => (814245,911848,942750)
  | 7 => (794310,882426,910175)
  | 8 => (776847,857044,882181)

def order (s : Fin 9) : ℕ := 7 + s.val

def ends (s : Fin 9) : Fin 3 → ℤ × ℤ
  | 0 => (0, (knots s).1)
  | 1 => ((knots s).1, (knots s).2.1)
  | 2 => ((knots s).2.1, (knots s).2.2)

/-- Integer endpoints of one of 32 subdivisions; units are 1/(32,000,000). -/
def grid (s : Fin 9) (c : Fin 3) (i : Fin 32) : ℤ × ℤ :=
  let (p,q) := ends s c
  let u := p*(32-(i.val:ℤ)) + (i.val:ℤ)*q
  (u,u+q-p)

/-- Bernstein control for one positive part on an interval with no interior knot. -/
def singleControl (n j : ℕ) (u w y : ℤ) : ℤ :=
  if w ≤ 32*y then (32*y-u)^(n-j)*(32*y-w)^j else 0

def control (s : Fin 9) (c : Fin 3) (i : Fin 32) (j : ℕ) : ℤ :=
  let (a,b,d) := knots s
  let (u,w) := grid s c i
  2*singleControl (order s) j u w a - 2*singleControl (order s) j u w b +
    singleControl (order s) j u w d

def scale : ℤ := 32000000

/-- A common enclosure in real normalization is [-1/32,9/5] for every one
of the nine witnesses; its total width is 293/160, strictly less than two. -/
def controlsOK (s : Fin 9) (c : Fin 3) (i : Fin 32) (j : ℕ) : Prop :=
  let n := order s
  let v := (2 : ℤ)^(n-1)*control s c i j;
  -(scale^n) ≤ 32*v ∧ 5*v ≤ 9*scale^n

instance (s : Fin 9) (c : Fin 3) (i : Fin 32) (j : ℕ) :
    Decidable (controlsOK s c i j) := by unfold controlsOK; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
/-- The kernel checks all 9 × 3 × 32 finite cells at every relevant degree. -/
theorem controls_ok :
    ∀ (s : Fin 9) (c : Fin 3) (i : Fin 32) (j : Fin 16),
      j.val ≤ order s → controlsOK s c i j.val := by decide +kernel

/-- The same facts indexed without a padded degree. -/
theorem controls_bound (s : Fin 9) (c : Fin 3) (i : Fin 32) {j : ℕ} (hj : j ≤ order s) :
    controlsOK s c i j := by
  have hn : order s ≤ 15 := by unfold order; have := s.isLt; omega
  exact controls_ok s c i ⟨j, by omega⟩ hj

/-- The five low-order exceptional pairs use other endpoint tests in the manuscript. -/
def usesSpline (n k : ℕ) : Bool :=
  3 ≤ k && k+4 ≤ n && !(n == 14 && k == 6) &&
    !(n == 15 && 4 ≤ k && k ≤ 7)

/-- The normalized endpoint jet Z. Cancelling factorials in
(2aʳ−2bʳ+cʳ)n!2ⁿ⁻¹/(10⁶ʳr!Dₖ) avoids interval rounding altogether. -/
def jet (s : Fin 9) (k : ℕ) : ℚ :=
  let (a,b,c) := knots s
  let n := order s
  let r := n-k
  ((2*a^r-2*b^r+c^r : ℤ) : ℚ) * n.factorial * 2^(n-1) * (n+k) * (2*k).factorial /
    ((10:ℚ)^(6*r) * n * (n+k).factorial * 2^k * k.factorial)

/-- Coefficient and base of the near-region bound in (6). -/
def nearPref (n k : ℕ) : ℚ := ((n-1 : ℕ) : ℚ) / (((k+1 : ℕ) : ℚ) * ((n-1+k : ℕ) : ℚ))
def nearBase (n k : ℕ) : ℚ := 4 + 2*((k+1 : ℕ) : ℚ)/((n-k-1 : ℕ) : ℚ)

/-- Small orders use the central estimate of §4 when permitted, else (6). -/
def central (n k : ℕ) : ℚ :=
  if 12 ≤ n && k ≤ 5 then min ((3:ℚ)/((2*k+1 : ℕ):ℚ)) (1/5) else (3:ℚ)/((2*k+1 : ℕ):ℚ)

example : nearPref 7 3 = 1/6 ∧ nearBase 7 3 = 20/3 ∧ central 7 3 = 3/7 := by decide +kernel

def compareOK (s : Fin 9) (k : ℕ) : Prop :=
  let n := order s
  0 < jet s k ∧ central n k < jet s k ∧
    (nearPref n k)^n * (nearBase n k)^k < (jet s k)^n

instance (s : Fin 9) (k : ℕ) : Decidable (compareOK s k) := by
  unfold compareOK
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- No fractional powers or floating-point approximations: monotonicity of the
n-th power for positive real arguments reduces the near comparison to this test. -/
theorem strict_comparisons :
    ∀ (s : Fin 9) (k : Fin 12), usesSpline (order s) k.val = true → compareOK s k.val := by
  decide +kernel

theorem count_exact :
    ((List.finRange 9).map fun s =>
      ((List.finRange 12).filter fun k => usesSpline (order s) k.val).length).sum = 40 := by
  decide +kernel

#print axioms controls_bound
#print axioms strict_comparisons
#print axioms count_exact

end KiwiLean.R411.Spline
