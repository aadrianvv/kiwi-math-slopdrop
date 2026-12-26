import KiwiLean.R007.LowDyadicScales
import KiwiLean.R007.EarlyWingCoupling
import KiwiLean.R007.GeometricLetters
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # A common coupling for all low cut positions

Joining neighboring independent windows adds the deterministic errors
and the exceptional probabilities. No independence of the errors is
needed. The Gaussian coordinates retain their exact letter variances.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal Classical Topology

def cellSize (M : ℝ) (i : ℕ) := ((i:ℝ)+1)/M
def cellVar {M : ℝ} (hM : 0 < M) (i : ℕ) :=
  letterVariance (geomSuccess (boltzTilt M hM) i) (cellSize M i)
def whiteCells {M : ℝ} (hM : 0 < M) (o d : ℕ) :=
  Measure.pi (fun i : Fin d => gaussianReal 0 (cellVar hM (o+i.val)))
instance {M : ℝ} (hM : 0 < M) (o d : ℕ) : IsProbabilityMeasure (whiteCells hM o d) := by
  unfold whiteCells
  infer_instance

def discrepancy {M : ℝ} (hM : 0 < M) (o : ℕ) {d : ℕ} (x : Fin d → ℕ) (g : Fin d → ℝ)
    (k : ℕ) :=
  ∑ i : Fin d, cutW k (o+i.val) *
    (cellSize M (o+i.val) * centeredGeo (geomSuccess (boltzTilt M hM) (o+i.val)) (x i) - g i)

structure Block {M : ℝ} (hM : 0 < M) (o d : ℕ) (ε r : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  x : Ω → Fin d → ℕ
  g : Ω → Fin d → ℝ
  geom : MeasurePreserving x μ (tailWingLaw (boltzTilt M hM) o d)
  gauss : MeasurePreserving g μ (whiteCells hM o d)
  bad : Set Ω
  price : μ.real bad ≤ r
  bound : ∀ z ∉ bad, ∀ k : ℕ, 0 < k →
    |discrepancy hM o (x z) (g z) k| ≤ ε*(k:ℝ)^α

attribute [instance] Block.space Block.prob

def Block.join {M : ℝ} {hM : 0 < M} {d e : ℕ} {a b s t : ℝ}
    (A : Block hM 0 d a s) (B : Block hM d e b t) : Block hM 0 (d+e) (a+b) (s+t) where
  Ω := A.Ω × B.Ω
  μ := A.μ.prod B.μ
  x z := Fin.append (A.x z.1) (B.x z.2)
  g z := Fin.append (A.g z.1) (B.g z.2)
  geom := by
    have H := append_product d e (fun i => geometricMeasure (geomSuccess (boltzTilt M hM) i.val))
    simp only [Fin.val_castAdd,Fin.val_natAdd] at H
    have h := A.geom.prod B.geom
    simp only [tailWingLaw,Nat.zero_add] at h ⊢
    exact H.comp h
  gauss := by
    have H := append_product d e (fun i => gaussianReal 0 (cellVar hM i.val))
    simp only [Fin.val_castAdd,Fin.val_natAdd] at H
    have h := A.gauss.prod B.gauss
    simp only [whiteCells,Nat.zero_add] at h ⊢
    exact H.comp h
  bad := (A.bad ×ˢ Set.univ) ∪ (Set.univ ×ˢ B.bad)
  price := by
    apply (measureReal_union_le _ _).trans
    rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,probReal_univ,mul_one,one_mul]
    exact add_le_add A.price B.price
  bound := by
    intro z hz k hk
    have h1 := A.bound z.1 (fun h => hz (.inl ⟨h,Set.mem_univ _⟩)) k hk
    have h2 := B.bound z.2 (fun h => hz (.inr ⟨Set.mem_univ _,h⟩)) k hk
    simp only [discrepancy,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
      Fin.val_castAdd,Fin.val_natAdd,Nat.zero_add,add_mul] at h1 h2 ⊢
    exact (abs_add_le ..).trans (add_le_add h1 h2)

#print axioms Block.join
end KiwiLean.R007.Switch.Low
