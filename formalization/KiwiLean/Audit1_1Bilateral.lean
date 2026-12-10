module

public import KiwiLean.Audit1_1MomentDefs

import Mathlib.Algebra.Ring.Parity
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The reflection from triangular moments to weighted disk sums on the
half-integer lattice. -/

@[expose] public section
namespace KiwiLean.Audit1_1

open Finset

/-- Both integers `u` and `-1-u` represent the same nonnegative index. -/
def reflectedIndex : ℤ → ℕ
  | .ofNat u => u
  | .negSucc u => u

@[simp] theorem reflectedIndex_ofNat (u : ℕ) : reflectedIndex (u : ℤ) = u := rfl

@[simp] theorem reflectedIndex_negSucc (u : ℕ) : reflectedIndex (Int.negSucc u) = u := rfl

private theorem triangular_reflected_double (u : ℤ) :
    (triangular (reflectedIndex u) : ℤ)*2 = u*(u+1) := by
  have h (v : ℕ) : (triangular v : ℤ)*2 = (v:ℤ)*((v:ℤ)+1) := by
    exact_mod_cast Nat.div_mul_cancel v.two_dvd_mul_add_one
  cases u with
  | ofNat v => exact h v
  | negSucc v =>
      rw [reflectedIndex_negSucc, h, Int.negSucc_eq]
      ring

/-- The nonnegative triangular exponent is also the usual signed quadratic. -/
theorem triangular_reflected_int (u : ℤ) :
    (triangular (reflectedIndex u) : ℤ) = u*(u+1)/2 := by
  rw [← triangular_reflected_double, Int.mul_ediv_cancel _ (by decide : (2:ℤ) ≠ 0)]

/-- The shift by `(1/2, 1/2)` in the plane. -/
noncomputable def halfLatticePoint (a : ℤ×ℤ) : ℝ×ℝ :=
  ((a.1:ℝ)+1/2, (a.2:ℝ)+1/2)

/-- The squared radius of the disk for the moment indexed by `n`. -/
noncomputable def latticeDiskRadiusSq (n : ℕ) : ℝ := 2*((n:ℝ)+1/4)

/-- The truncated radial power at the shifted lattice point. -/
noncomputable def latticeDiskPower (j n : ℕ) (a : ℤ×ℤ) : ℝ :=
  (max (latticeDiskRadiusSq n -
    ((halfLatticePoint a).1^2 + (halfLatticePoint a).2^2)) 0)^j

/-- The triangular-index phase on the full integer lattice. -/
noncomputable def latticePhase (ζ : ℂ) (a : ℤ×ℤ) : ℂ :=
  ζ^(triangular (reflectedIndex a.1) + triangular (reflectedIndex a.2))

/-- The same phase using the signed triangular-number formula. -/
theorem latticePhase_eq_zpow (ζ : ℂ) (a : ℤ×ℤ) :
    latticePhase ζ a = ζ^(a.1*(a.1+1)/2+a.2*(a.2+1)/2) := by
  rw [← triangular_reflected_int a.1, ← triangular_reflected_int a.2, ← Int.natCast_add,
    zpow_natCast]
  rfl

/-- The exact half-integer square identity in both coordinates. -/
theorem triangular_reflected_sum_eq (a : ℤ×ℤ) :
    (triangular (reflectedIndex a.1) : ℝ) + (triangular (reflectedIndex a.2) : ℝ) =
      ((halfLatticePoint a).1^2 + (halfLatticePoint a).2^2 - 1/2)/2 := by
  have h (u : ℤ) : (triangular (reflectedIndex u) : ℝ)*2 = (u:ℝ)*((u:ℝ)+1) := by
    exact_mod_cast triangular_reflected_double u
  simp only [halfLatticePoint]
  nlinarith only [h a.1, h a.2]

theorem latticeDiskRadiusSq_sub (n : ℕ) (a : ℤ×ℤ) :
    latticeDiskRadiusSq n - ((halfLatticePoint a).1^2 + (halfLatticePoint a).2^2) =
      2*((n:ℝ) - triangular (reflectedIndex a.1) - triangular (reflectedIndex a.2)) := by
  unfold latticeDiskRadiusSq
  linarith only [triangular_reflected_sum_eq a]

/-- An integer determines its reflected index and one of the two signs. -/
def intReflectionEquiv : ℤ ≃ ℕ × Bool where
  toFun
    | .ofNat u => (u, true)
    | .negSucc u => (u, false)
  invFun p := if p.2 then Int.ofNat p.1 else Int.negSucc p.1
  left_inv u := by cases u <;> rfl
  right_inv := by rintro ⟨u, _ | _⟩ <;> rfl

private theorem intReflectionEquiv_fst (u : ℤ) :
    (intReflectionEquiv u).1 = reflectedIndex u := by
  cases u <;> rfl

/-- The two independent reflections in the coordinate axes. -/
def reflectedPairEquiv : (ℤ×ℤ) ≃ (ℕ×ℕ) × (Bool×Bool) :=
  (intReflectionEquiv.prodCongr intReflectionEquiv).trans
    (Equiv.prodProdProdComm ℕ Bool ℕ Bool)

private theorem reflectedPairEquiv_fst (a : ℤ×ℤ) :
    (reflectedPairEquiv a).1 = (reflectedIndex a.1, reflectedIndex a.2) :=
  Prod.ext (intReflectionEquiv_fst a.1) (intReflectionEquiv_fst a.2)

/-- The finite disk of reflected triangular pairs. -/
def reflectedPairs (n : ℕ) : Finset (ℤ×ℤ) :=
  ((triangularPairs n) ×ˢ (univ : Finset (Bool×Bool))).map reflectedPairEquiv.symm.toEmbedding

@[simp] theorem mem_reflectedPairs {n : ℕ} {a : ℤ×ℤ} :
    a ∈ reflectedPairs n ↔
      triangular (reflectedIndex a.1) + triangular (reflectedIndex a.2) ≤ n := by
  simp only [reflectedPairs, mem_map, Equiv.toEmbedding_apply, Equiv.symm_apply_eq,
    exists_eq_right, mem_product, mem_univ, and_true, reflectedPairEquiv_fst, mem_triangularPairs]

theorem latticeDiskPower_zero_of_not_mem {j n : ℕ} (hj : 0 < j) {a : ℤ×ℤ}
    (ha : a ∉ reflectedPairs n) : latticeDiskPower j n a = 0 := by
  have hs : (n:ℝ) ≤ (triangular (reflectedIndex a.1):ℝ) +
      (triangular (reflectedIndex a.2):ℝ) := by
    exact_mod_cast (le_of_lt (not_le.mp (mt mem_reflectedPairs.mpr ha)))
  rw [latticeDiskPower, latticeDiskRadiusSq_sub, max_eq_right (by linarith),
    zero_pow hj.ne']

/-- Every weighted disk sum here is finitely supported, including after
finite Fourier modulation. -/
theorem summable_weighted_latticeDiskPower {j : ℕ} (hj : 0 < j) (n : ℕ)
    (w : (ℤ×ℤ) → ℂ) :
    Summable (fun a => w a * (latticeDiskPower j n a : ℂ)) := by
  apply summable_of_ne_finset_zero (s := reflectedPairs n)
  intro a ha
  simp [latticeDiskPower_zero_of_not_mem hj ha]

private theorem latticeDiskPower_eq_nat_pow {j n : ℕ} {a : ℤ×ℤ}
    (ha : a ∈ reflectedPairs n) :
    (latticeDiskPower j n a : ℂ) =
      (2:ℂ)^j * ((n-triangular (reflectedIndex a.1)-triangular (reflectedIndex a.2) : ℕ):ℂ)^j := by
  have hn := mem_reflectedPairs.mp ha
  have h₁ : triangular (reflectedIndex a.1) ≤ n := by omega
  have h₂ : triangular (reflectedIndex a.2) ≤ n-triangular (reflectedIndex a.1) := by omega
  have hcast : ((n-triangular (reflectedIndex a.1)-triangular (reflectedIndex a.2) : ℕ):ℝ) =
      (n:ℝ) - triangular (reflectedIndex a.1) - triangular (reflectedIndex a.2) := by
    rw [Nat.cast_sub h₂, Nat.cast_sub h₁]
  rw [latticeDiskPower, latticeDiskRadiusSq_sub, ← hcast, max_eq_left (by positivity),
    mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  simp

/-- The finite disk sum before dividing by the reflection and radius factors. -/
theorem latticePhase_diskPower_sum (ζ : ℂ) (j n : ℕ) :
    (∑ a ∈ reflectedPairs n, latticePhase ζ a * (latticeDiskPower j n a : ℂ)) =
      (4*2^j : ℂ) * triangularMoment ζ j n := by
  rw [reflectedPairs, sum_map, sum_product, triangularMoment, mul_sum]
  apply sum_congr rfl
  intro a ha
  have href (b : Bool×Bool) :
      (reflectedIndex (reflectedPairEquiv.symm (a,b)).1,
        reflectedIndex (reflectedPairEquiv.symm (a,b)).2) = a := by
    rw [← reflectedPairEquiv_fst, Equiv.apply_symm_apply]
  have hab (b : Bool×Bool) : reflectedPairEquiv.symm (a,b) ∈ reflectedPairs n := by
    apply mem_reflectedPairs.mpr
    rw [show reflectedIndex (reflectedPairEquiv.symm (a,b)).1 = a.1 from congrArg Prod.fst (href b),
      show reflectedIndex (reflectedPairEquiv.symm (a,b)).2 = a.2 from congrArg Prod.snd (href b)]
    exact mem_triangularPairs.mp ha
  let v := (2:ℂ)^j *
    (ζ^(triangular a.1+triangular a.2)*((n-triangular a.1-triangular a.2 : ℕ):ℂ)^j)
  have hval (b : Bool×Bool) :
      latticePhase ζ (reflectedPairEquiv.symm (a,b)) *
        (latticeDiskPower j n (reflectedPairEquiv.symm (a,b)) : ℂ) = v := by
    rw [latticePhase, latticeDiskPower_eq_nat_pow (hab b),
      show reflectedIndex (reflectedPairEquiv.symm (a,b)).1 = a.1 from congrArg Prod.fst (href b),
      show reflectedIndex (reflectedPairEquiv.symm (a,b)).2 = a.2 from congrArg Prod.snd (href b)]
    dsimp only [v]
    ring
  simp only [Equiv.toEmbedding_apply, hval, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_bool, nsmul_eq_mul, v]
  push_cast
  ring

/-- Reflection gives four copies of each nonnegative pair, and the
radius normalization gives the additional factor `2^j`. -/
theorem triangularMoment_eq_bilateral (ζ : ℂ) {j : ℕ} (hj : 0 < j) (n : ℕ) :
    triangularMoment ζ j n =
      (∑' a : ℤ×ℤ, latticePhase ζ a * (latticeDiskPower j n a : ℂ)) / (4*2^j) := by
  rw [tsum_eq_sum (s := reflectedPairs n) (fun a ha => by
    simp [latticeDiskPower_zero_of_not_mem hj ha]), latticePhase_diskPower_sum]
  have hne : (4*2^j : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  exact (mul_div_cancel_left₀ _ hne).symm

#print axioms triangular_reflected_int
#print axioms latticePhase_eq_zpow
#print axioms summable_weighted_latticeDiskPower
#print axioms triangularMoment_eq_bilateral

end KiwiLean.Audit1_1
