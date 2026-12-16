module

public import KiwiLean.R402.FixedSurfaceLineBound
public import KiwiLean.R401.ApolarAlgebra
public import Mathlib.Algebra.Polynomial.Homogenize

@[expose] public section

/-!
# R402 §5: the compatible line trace contains no nonzero ideal

An ideal in the kernel supplies a nonzero remainder of degree below
deg p. Homogenize the remainder in that degree and test it against
the entire complementary grade. Minimality of the binary apolar
degree contradicts the resulting low-degree apolar relation.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceLineTrace

open MvPolynomial Module
open R401.ApolarTrace R401.ApolarAlgebra
open FixedSurfaceLineBound
open scoped Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- Dehomogenization in the manuscript's affine chart [1:t]. -/
def dehom : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  MvPolynomial.aeval ![1, Polynomial.X]

def swapVariables : Fin 2 → Fin 2 := ![1, 0]

def homogeneousLift (f : K[X]) (d : ℕ) : H (Fin 2) K d :=
  ⟨rename swapVariables (f.homogenize d), by
    change (rename swapVariables (f.homogenize d)).IsHomogeneous d
    exact (Polynomial.isHomogeneous_homogenize f).rename_isHomogeneous⟩

theorem dehom_homogeneousLift (f : K[X]) (d : ℕ) (fits : f.natDegree ≤ d) :
    dehom (homogeneousLift f d).val = f := by
  rw [homogeneousLift, dehom, aeval_rename]
  have swapped : (![1, Polynomial.X] : Fin 2 → K[X]) ∘ swapVariables = ![Polynomial.X, 1] := by
    funext i
    fin_cases i <;> rfl
  rw [swapped, Polynomial.aeval_homogenize_X_one f fits]

/-- Dehomogenize and reduce in the actual line quotient. -/
def lineRead (p : K[X]) : MvPolynomial (Fin 2) K →ₐ[K] AdjoinRoot p :=
  (Polynomial.aeval (AdjoinRoot.root p)).comp dehom

theorem lineRead_apply (p : K[X]) (F : MvPolynomial (Fin 2) K) :
    lineRead p F = AdjoinRoot.mk p (dehom F) := by simp [lineRead]

/-- Compatibility of an actual line functional with the degree-k binary top trace. -/
def CompatibleLineTrace {k : ℕ} (p : K[X]) (G : H (Fin 2) K k →ₗ[K] K)
    (L : AdjoinRoot p →ₗ[K] K) : Prop :=
  ∀ F : H (Fin 2) K k, L (lineRead p F.val) = G F

private theorem AdjoinRoot_remainder_lt {p : K[X]} (monic : p.Monic) (positive : 0 < p.natDegree)
    (x : AdjoinRoot p) : (AdjoinRoot.modByMonicHom monic x).natDegree < p.natDegree := by
  have nonunit : p ≠ 1 := by
    intro eq
    simp [eq] at positive
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.modByMonicHom_mk]
  exact Polynomial.natDegree_modByMonic_lt g monic nonunit

/-- The precise ideal-free input for Eq.(11), deduced from the actual minimal
binary apolar degree and the trace compatibility. This avoids requiring a
factorization or a separate decomposition into local factors. -/
theorem lineTrace_idealFree_of_apolar_min {k : ℕ} (p : K[X]) (monic : p.Monic)
    (positive : 0 < p.natDegree) (fits : p.natDegree ≤ k + 1)
    (G : H (Fin 2) K k →ₗ[K] K) (L : AdjoinRoot p →ₗ[K] K)
    (compatible : CompatibleLineTrace p G L)
    (minimum : ∀ {d : ℕ} (F : H (Fin 2) K d), d < p.natDegree →
      F.val ∈ apolarIdeal G → F.val = 0) :
    IdealFree L.ker := by
  intro I hI
  apply bot_unique
  intro x hx
  apply (Submodule.mem_bot _).mpr
  by_contra nonzero
  let f := AdjoinRoot.modByMonicHom monic x
  have rep : AdjoinRoot.mk p f = x := AdjoinRoot.mk_leftInverse monic x
  have f_nonzero : f ≠ 0 := fun eq => nonzero (by rw [← rep, eq, map_zero])
  let d := f.natDegree
  have lower : d < p.natDegree := AdjoinRoot_remainder_lt monic positive x
  have enough : d ≤ k := by omega
  let F := homogeneousLift f d
  have F_read : lineRead p F.val = x := by
    rw [lineRead_apply, dehom_homogeneousLift f d le_rfl, rep]
  have apolar : F.val ∈ apolarIdeal G := by
    apply (apolar_mem_iff_complement G F.property).mpr
    intro Q
    let product : H (Fin 2) K k := ⟨F.val * Q.val, by
      have grade := (show F.val.IsHomogeneous d from F.property).mul Q.property
      rwa [Nat.add_sub_of_le enough] at grade⟩
    change extendTop G product.val = 0
    rw [extendTop_at_top, ← compatible product]
    change L (lineRead p (F.val * Q.val)) = 0
    rw [map_mul, F_read, mul_comm]
    exact LinearMap.mem_ker.mp (hI (I.mul_mem_left _ hx))
  have F_zero := minimum F lower apolar
  have h := congrArg dehom F_zero
  rw [dehom_homogeneousLift f d le_rfl, map_zero] at h
  exact f_nonzero h

/-- The dehomogenized lower apolar grades lie in the degree-k line functional's
kernel: multiply by U₀^(k-l), which is 1 after dehomogenization. -/
theorem lineRead_mem_ker_of_apolar {k l : ℕ} (p : K[X]) (G : H (Fin 2) K k →ₗ[K] K)
    (L : AdjoinRoot p →ₗ[K] K) (compatible : CompatibleLineTrace p G L)
    (within : l ≤ k) (F : H (Fin 2) K l) (apolar : F.val ∈ apolarIdeal G) :
    lineRead p F.val ∈ L.ker := by
  let product : H (Fin 2) K k := ⟨(X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (k - l) * F.val, by
    have grade := ((isHomogeneous_X K (0 : Fin 2)).pow (k - l)).mul F.property
    rwa [one_mul, Nat.sub_add_cancel within] at grade⟩
  have frozen : lineRead p product.val = lineRead p F.val := by
    simp [product, lineRead, dehom]
  have zero : extendTop G product.val = 0 := by
    change extendTop G ((X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (k - l) * F.val) = 0
    rw [mul_comm]
    exact apolar _
  rw [extendTop_at_top, ← compatible product, frozen] at zero
  exact LinearMap.mem_ker.mpr zero

end

end KiwiLean.R402.FixedSurfaceLineTrace
