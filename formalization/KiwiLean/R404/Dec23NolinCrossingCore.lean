import KiwiLean.R404.Dec23StripWindowCore
import KiwiLean.R404.TriangularSiteLawMonotone
/-! Nolin (3.1) is the smallest positive integer at which a literal
minority-color square crossing has small probability. No bound on L
outside a small neighborhood is postulated. The finite code at exactly
p=1/2 is never used; the extended version has the paper's value ∞. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm RectPivotal

def minority (p:Icc (0:ℝ) 1):Icc (0:ℝ) 1 := min p (unitInterval.symm p)
def below (ε:ℝ) (p:Icc (0:ℝ) 1) (n:ℕ):Prop :=
  0<n ∧ (siteLaw (minority p)).real (horizontalRect 0 0 n n)≤ε

/-- Totalization on the empty set of crossing tests uses the harmless
value 1. This case is excluded at every noncritical parameter below
by one near-critical witness and actual monotonicity. -/
def crossingLength (ε:ℝ)(p:Icc (0:ℝ) 1):ℕ :=
  if has:∃n,below ε p n then Nat.find has else 1

def extendedLength (ε:ℝ)(p:Icc (0:ℝ) 1):WithTop ℕ :=
  if p=critical then ⊤ else (crossingLength ε p:ℕ)

theorem crossingLength_pos (ε:ℝ)(p:Icc (0:ℝ) 1):0<crossingLength ε p := by
  unfold crossingLength
  split
  next h => exact (Nat.find_spec h).1
  next => decide

theorem crossingLength_min {ε:ℝ}{p:Icc (0:ℝ) 1} {n:ℕ} (h:below ε p n):
    crossingLength ε p≤n:=by
  simp only [crossingLength,dite_eq_left (show ∃m,below ε p m from ⟨n,h⟩)]
  exact Nat.find_min' _ h

theorem minority_formula (p:Icc (0:ℝ) 1):
    (minority p:ℝ)=1/2-|(p:ℝ)-1/2| := by
  by_cases low:(p:ℝ)≤1/2
  · have cmp:p≤unitInterval.symm p:=by change (p:ℝ)≤1-(p:ℝ);linarith
    rw [minority,min_eq_left cmp,abs_of_nonpos (sub_nonpos.mpr low)]
    ring
  have cmp:unitInterval.symm p≤p:=by change 1-(p:ℝ)≤(p:ℝ);linarith only [lt_of_not_ge low]
  rw [minority,min_eq_right cmp,unitInterval.coe_symm_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge low))]
  ring

theorem monotone_test {p q:Icc (0:ℝ) 1}{ε:ℝ}{n:ℕ} (cmp:minority p≤minority q)
    (test:below ε q n):below ε p n := by
  refine ⟨test.1,?_⟩
  exact (siteLaw_real_mono_of_increasing cmp
    ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _))
    (upper_increasing (upper_horizontalRect 0 0 n n))).trans test.2

#print axioms crossingLength_min
#print axioms monotone_test
end KiwiLean.R404.Triangular.Nolin
