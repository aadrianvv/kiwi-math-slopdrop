module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Choose.Consecutive
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Tactic

@[expose] public section

/-!
# R401 §4: two-parameter cancellation and higher Taylor coefficients

The ambient ring may have zero divisors, as an Artinian algebra does.
The cancellation works because the two independent formal parameters
differ by a regular element, not because the algebra is a domain.
The second calculation isolates the only term that can contribute to
a specified coefficient after the pencil's kernel equation.
-/

namespace KiwiLean.R401.PencilTaylor

open scoped PowerSeries
open Finset

section Ring

variable {A : Type*} [CommRing A]

/-- Every binomial term contains enough copies of one of the two
annihilating forms. -/
theorem sum_pow_kills_pair (a b u v : A) {t h : ℕ} (size : 2 * t ≤ h)
    (leftKernel : a ^ t * u = 0) (rightKernel : b ^ t * v = 0) :
    (a + b) ^ h * u * v = 0 := by
  rw [add_pow, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hitLeft : t ≤ i
  · have zeroLeft : a ^ i * u = 0 := pow_mul_eq_zero_of_le hitLeft leftKernel
    calc
      _ = (a ^ i * u) * (b ^ (h - i) * (h.choose i : A) * v) := by ring
      _ = 0 := by rw [zeroLeft, zero_mul]
  · have sizeRight : t ≤ h - i := by omega
    have zeroRight : b ^ (h - i) * v = 0 := pow_mul_eq_zero_of_le sizeRight rightKernel
    calc
      _ = (b ^ (h - i) * v) * (a ^ i * (h.choose i : A) * u) := by ring
      _ = 0 := by rw [zeroRight, zero_mul]

/-- Generic version of the numerator cancellation before cancelling
the parameter difference. -/
theorem parameter_difference_kills_pair (P X z s u v : A) {t h : ℕ} (size : 2 * t ≤ h)
    (leftKernel : (P + z * X) ^ t * u = 0)
    (rightKernel : (P + s * X) ^ t * v = 0) :
    (s - z) ^ h * (P ^ h * u * v) = 0 := by
  have reexpress : (s - z) * P = s * (P + z * X) + (-z) * (P + s * X) := by ring
  have left : (s * (P + z * X)) ^ t * u = 0 := by
    rw [mul_pow, mul_assoc, leftKernel, mul_zero]
  have right : ((-z) * (P + s * X)) ^ t * v = 0 := by
    rw [mul_pow, mul_assoc, rightKernel, mul_zero]
  calc
    _ = ((s - z) * P) ^ h * u * v := by rw [mul_pow]; ring
    _ = 0 := by rw [reexpress]; exact sum_pow_kills_pair _ _ _ _ size left right

/-- The parameter difference `s-z` has zero kernel on nested formal power
series even when the coefficient ring has zero divisors. Compare
successive coefficients of the outer parameter, cancelling the inner
variable each time. -/
private theorem twoParameterDifference_regular (w : PowerSeries (PowerSeries A))
    (killed : (PowerSeries.X - PowerSeries.C (PowerSeries.X : PowerSeries A)) * w = 0) :
    w = 0 := by
  apply PowerSeries.ext
  intro i
  simp only [map_zero]
  have coeffEquation (i : ℕ) :
      PowerSeries.coeff i (PowerSeries.X * w) -
        PowerSeries.X * PowerSeries.coeff i w = 0 := by
    have hi := congrArg (PowerSeries.coeff (R := PowerSeries A) i) killed
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, map_zero] at hi
    exact hi
  have cancelInner (g : PowerSeries A) (hg : PowerSeries.X * g = 0) : g = 0 := by
    apply PowerSeries.X_pow_mul_injective (k := 1)
    simpa only [pow_one, mul_zero] using hg
  induction i with
  | zero =>
    have h := coeffEquation 0
    rw [PowerSeries.coeff_zero_X_mul, zero_sub, neg_eq_zero] at h
    exact cancelInner _ h
  | succ i ih =>
    have previous :
        PowerSeries.coeff (i+1) (PowerSeries.X * w) = PowerSeries.coeff i w := by
      simpa only [pow_one] using PowerSeries.coeff_X_pow_mul w 1 i
    have h := coeffEquation (i+1)
    rw [previous, ih, zero_sub, neg_eq_zero] at h
    exact cancelInner _ h

private theorem twoParameterDifference_pow_regular (h : ℕ) (w : PowerSeries (PowerSeries A))
    (killed : (PowerSeries.X - PowerSeries.C (PowerSeries.X : PowerSeries A)) ^ h * w = 0) :
    w = 0 := by
  induction h with
  | zero => simpa only [pow_zero, one_mul] using killed
  | succ h ih =>
    rw [pow_succ', mul_assoc] at killed
    exact ih (twoParameterDifference_regular _ killed)

/-- The single-parameter contraction pencil in the formal series ring. -/
noncomputable def pencil (P X : A) : PowerSeries A :=
  PowerSeries.C P + PowerSeries.X * PowerSeries.C X

/-- Section 4, equation (7), in two independent formal parameters.
The left section depends on the inner variable z and the right
section on the outer variable s. -/
theorem twoParameter_kernel_pairing (P X : A) (u v : PowerSeries A)
    {t h : ℕ} (size : 2 * t ≤ h) (leftKernel : pencil P X ^ t * u = 0)
    (rightKernel : pencil P X ^ t * v = 0) :
    (PowerSeries.C (PowerSeries.C P) : PowerSeries (PowerSeries A)) ^ h *
      PowerSeries.C u * PowerSeries.map (PowerSeries.C (R := A)) v = 0 := by
  let c : A →+* PowerSeries (PowerSeries A) :=
    (PowerSeries.C (R := PowerSeries A)).comp (PowerSeries.C (R := A))
  let z : PowerSeries (PowerSeries A) := PowerSeries.C PowerSeries.X
  let s : PowerSeries (PowerSeries A) := PowerSeries.X
  have leftLift : (c P + z * c X) ^ t * PowerSeries.C u = 0 := by
    simpa only [pencil, map_mul, map_pow, map_add, map_zero, c, RingHom.comp_apply, z] using
      congrArg (PowerSeries.C (R := PowerSeries A)) leftKernel
  have rightLift : (c P + s * c X) ^ t * PowerSeries.map (PowerSeries.C (R := A)) v = 0 := by
    simpa only [pencil, map_mul, map_pow, map_add, map_zero, PowerSeries.map_C,
      PowerSeries.map_X, c, RingHom.comp_apply, s] using
      congrArg (PowerSeries.map (PowerSeries.C (R := A))) rightKernel
  apply twoParameterDifference_pow_regular h
  exact parameter_difference_kills_pair (c P) (c X) z s _ _ size leftLift rightLift

/-- Each pair of Taylor coefficients is isotropic for the same
multiplication pairing. No dependence on an identification of s and z. -/
theorem pair_coefficients_killed (P X : A) (u v : PowerSeries A) {t h : ℕ}
    (size : 2 * t ≤ h) (leftKernel : pencil P X ^ t * u = 0)
    (rightKernel : pencil P X ^ t * v = 0) (i j : ℕ) :
    P ^ h * PowerSeries.coeff i u * PowerSeries.coeff j v = 0 := by
  have paired := twoParameter_kernel_pairing P X u v size leftKernel rightKernel
  have outer : (PowerSeries.C P) ^ h * u * PowerSeries.C (PowerSeries.coeff j v) = 0 := by
    have obs := congrArg (PowerSeries.coeff (R := PowerSeries A) j) paired
    rw [← map_pow (PowerSeries.C (R := PowerSeries A)), ← map_mul (PowerSeries.C (R := PowerSeries A)),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_map, map_zero] at obs
    exact obs
  have combined : (PowerSeries.C P) ^ h * u * PowerSeries.C (PowerSeries.coeff j v) =
      PowerSeries.C (P ^ h * PowerSeries.coeff j v) * u := by
    rw [map_mul, map_pow]
    ring
  rw [combined] at outer
  have inner := congrArg (PowerSeries.coeff (R := A) i) outer
  rw [PowerSeries.coeff_C_mul, map_zero] at inner
  calc
    _ = (P ^ h * PowerSeries.coeff j v) * PowerSeries.coeff i u := by ring
    _ = 0 := inner

/-- When all smaller orders pick too many kernel-annihilating factors,
the coefficient of degree b receives only the term with b factors of
the parameter. This captures the binomial mechanism behind (9). -/
private theorem coeff_constant_power (P X : A) (u : PowerSeries A) {t r b : ℕ}
    (kernel : pencil P X ^ t * u = 0) (degreeEnough : b ≤ r)
    (lesserOrdersDie : ∀ i < b, t ≤ r - i) :
    P ^ r * PowerSeries.coeff b u =
      (-X) ^ b * P ^ (r - b) * (r.choose b : A) * PowerSeries.coeff 0 u := by
  let Q := pencil P X
  let shifted : PowerSeries A := PowerSeries.X * PowerSeries.C (-X)
  let tail (i : ℕ) := PowerSeries.C ((-X) ^ i) * Q ^ (r-i) * (r.choose i : PowerSeries A) * u
  have split : PowerSeries.C P = shifted + Q := by
    simp only [shifted, Q, pencil, map_neg]
    ring
  have expanded : (PowerSeries.C P) ^ r * u =
      ∑ i ∈ Finset.range (r + 1), PowerSeries.X ^ i * tail i := by
    rw [split, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [shifted, tail, mul_pow, map_pow]
    ring
  calc
    _ = PowerSeries.coeff b ((PowerSeries.C P) ^ r * u) := by
      rw [← map_pow (PowerSeries.C (R := A)), PowerSeries.coeff_C_mul]
    _ = PowerSeries.coeff 0 (tail b) := by
      rw [expanded, map_sum, Finset.sum_eq_single b]
      · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
      · intro i _ ne
        by_cases small : i < b
        · have zeroTerm : Q ^ (r - i) * u = 0 :=
            pow_mul_eq_zero_of_le (lesserOrdersDie i small) kernel
          have factorKilled : tail i =
              (PowerSeries.C ((-X)^i) * (r.choose i : PowerSeries A)) *
                (Q ^ (r-i) * u) := by unfold tail; ring
          rw [factorKilled, zeroTerm, mul_zero, mul_zero, map_zero]
        · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ i ≤ b)]
      · intro absent
        exact (absent (Finset.mem_range.mpr (Nat.lt_succ_of_le degreeEnough))).elim
    _ = _ := by
      simp [tail, PowerSeries.coeff_zero_eq_constantCoeff_apply, Q, pencil]

/-- Section 4, equation (9): the exact surviving coefficient and the
next-power vanishing. Works before any characteristic restrictions;
nonvanishing of the coefficient is a separate arithmetic fact. -/
theorem higher_pencil_coefficient (P X : A) (u : PowerSeries A) {t : ℕ} (b : ℕ)
    (positive : 0 < t) (kernel : pencil P X ^ t * u = 0) :
    P ^ (t - 1 + b) * PowerSeries.coeff b u =
        (-1 : A) ^ b * ((t - 1 + b).choose b : A) * X ^ b *
          P ^ (t - 1) * PowerSeries.coeff 0 u ∧
      P ^ (t + b) * PowerSeries.coeff b u = 0 := by
  constructor
  · rw [coeff_constant_power P X u kernel (by omega) (by intro i hi; omega),
      show t - 1 + b - b = t - 1 by omega, show -X = (-1 : A) * X by ring, mul_pow]
    ring
  · have baseKernel : P ^ t * PowerSeries.coeff 0 u = 0 := by
      have atZero := congrArg (PowerSeries.constantCoeff (R := A)) kernel
      simpa [pencil, PowerSeries.coeff_zero_eq_constantCoeff_apply] using atZero
    rw [coeff_constant_power P X u kernel (by omega) (by intro i hi; omega),
      Nat.add_sub_cancel]
    calc
      _ = ((-X)^b * ((t+b).choose b : A)) * (P^t * PowerSeries.coeff 0 u) := by ring
      _ = 0 := by rw [baseKernel, mul_zero]

/-- In the order of the manuscript's filtration, multiplying the current
image by an additional `P^k` kills all earlier Taylor orders. The
current order retains its exact binomial coefficient. -/
theorem filtered_pencil_coefficient (P X : A) (u : PowerSeries A) {t h : ℕ} (k : ℕ)
    (positive : 0 < t) (within : t ≤ h) (kernel : pencil P X ^ t * u = 0) :
    let b := h - t + 1 + k
    (P ^ k * (P ^ h * PowerSeries.coeff b u) =
      (-1 : A) ^ b * ((t - 1 + b).choose b : A) * X ^ b *
        P ^ (t - 1) * PowerSeries.coeff 0 u) ∧
      ∀ a < b, P ^ k * (P ^ h * PowerSeries.coeff a u) = 0 := by
  let b := h - t + 1 + k
  change _ ∧ ∀ a < b, _
  have exponent : k + h = t - 1 + b := by dsimp [b]; omega
  constructor
  · rw [← mul_assoc, ← pow_add, exponent]
    exact (higher_pencil_coefficient P X u b positive kernel).1
  · intro a ha
    rw [← mul_assoc, ← pow_add]
    apply pow_mul_eq_zero_of_le (m := t + a) (by omega)
    exact (higher_pencil_coefficient P X u a positive kernel).2

end Ring

section Span

variable (K : Type*) {A : Type*} [CommSemiring K] [CommRing A] [Algebra K A]

/-- The submodule spanned by the Taylor coefficients of kernel sections. -/
def kernelCoefficientSpan (P X : A) (t : ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ (u : PowerSeries A) (i : ℕ),
    pencil P X ^ t * u = 0 ∧ PowerSeries.coeff i u = x}

/-- Equation (7) makes the whole span of Taylor coefficients isotropic,
not merely each section or each matching coefficient. -/
theorem kernelCoefficientSpan_pairwise_killed (P X : A) {t h : ℕ} (size : 2 * t ≤ h)
    {x y : A} (hx : x ∈ kernelCoefficientSpan K P X t)
    (hy : y ∈ kernelCoefficientSpan K P X t) : P ^ h * x * y = 0 := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => P ^ h * x * y = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro x y ⟨u,i,hu,rfl⟩ ⟨v,j,hv,rfl⟩
    exact pair_coefficients_killed P X u v size hu hv i j
  · intro y _
    rw [mul_zero, zero_mul]
  · intro x _
    rw [mul_zero]
  · intro x y z _ _ _ hx hy
    rw [mul_add, add_mul, hx, hy, add_zero]
  · intro x y z _ _ _ hy hz
    rw [mul_add, hy, hz, add_zero]
  · intro c x y _ _ hxy
    rw [Algebra.smul_def]
    calc
      _ = algebraMap K A c * (P ^ h * x * y) := by ring
      _ = 0 := by rw [hxy, mul_zero]
  · intro c x y _ _ hxy
    rw [Algebra.smul_def]
    calc
      _ = algebraMap K A c * (P ^ h * x * y) := by ring
      _ = 0 := by rw [hxy, mul_zero]

end Span

section Dimension

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Section 4, equation (8), as pure linear algebra. Add the entire
radical to the isotropic subspace without altering its image. The
orthogonal-complement dimension identity and rank-nullity then
give twice the image dimension as a lower bound for the rank. -/
theorem twice_finrank_map_le_rank_of_pairwise_zero (B : LinearMap.BilinForm K V)
    (symmetric : B.IsSymm) (W : Submodule K V)
    (isotropic : ∀ x ∈ W, ∀ y ∈ W, B x y = 0) :
    2 * Module.finrank K (W.map B) ≤ Module.finrank K B.range := by
  let L : Submodule K V := W ⊔ B.ker
  have radInL : B.ker ≤ L := le_sup_right
  have LIsotropic : ∀ x ∈ L, ∀ y ∈ L, B x y = 0 := by
    intro x hx y hy
    obtain ⟨wx, hwx, rx, hrx, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨wy, hwy, ry, hry, rfl⟩ := Submodule.mem_sup.mp hy
    have leftRad : B rx = 0 := LinearMap.mem_ker.mp hrx
    have rightRadVec : B ry = 0 := LinearMap.mem_ker.mp hry
    have rightRad : B wx ry = 0 := symmetric.eq_iff.mpr (by rw [rightRadVec]; rfl)
    have addLeft : B (wx + rx) = B wx := by rw [map_add, leftRad, add_zero]
    rw [addLeft, map_add, rightRad, add_zero]
    exact isotropic wx hwx wy hwy
  have intoOrthogonal : L ≤ B.orthogonal L := by
    intro x hx
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    exact LIsotropic y hy x hx
  have orthRank := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) L
  rw [inf_eq_right.mpr radInL] at orthRank
  have monotone := Submodule.finrank_mono intoOrthogonal
  have fullRank := LinearMap.finrank_range_add_finrank_ker B
  have imageSame : L.map B = W.map B := by
    change (W ⊔ B.ker).map B = W.map B
    rw [Submodule.map_sup]
    have radMapsZero : B.ker.map B = ⊥ := by
      apply le_antisymm ?_ bot_le
      rintro x ⟨y,hy,rfl⟩
      have killed : B y = 0 := LinearMap.mem_ker.mp hy
      rw [killed]
      exact Submodule.zero_mem _
    rw [radMapsZero, sup_bot_eq]
  have rangeSame : (B.domRestrict L).range = W.map B := by
    rw [LinearMap.range_domRestrict, imageSame]
  have kernelSame : Module.finrank K (B.domRestrict L).ker = Module.finrank K B.ker := by
    rw [← Submodule.finrank_map_subtype_eq L (B.domRestrict L).ker,
      LinearMap.BilinForm.toLin_restrict_ker_eq_inf_ker, inf_eq_right.mpr radInL]
  have restrictedRank := LinearMap.finrank_range_add_finrank_ker (B.domRestrict L)
  rw [rangeSame, kernelSame] at restrictedRank
  omega

end Dimension

section Characteristic

variable {K : Type*} [Field K]

theorem signed_binomial_nonzero_charZero [CharZero K] {r b : ℕ} (h : b ≤ r) :
    (-1 : K) ^ b * (r.choose b : K) ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne')

theorem signed_binomial_nonzero_of_char_gt {p r b d : ℕ} [CharP K p]
    (hbr : b ≤ r) (hrd : r ≤ d) (hdp : d < p) :
    (-1 : K) ^ b * (r.choose b : K) ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro killed
  have hp : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right (by omega)
  have div : p ∣ r.choose b := (CharP.cast_eq_zero_iff K p _).mp killed
  obtain ⟨i, hi, hdiv⟩ := (hp.dvd_choose_iff (by omega : b < p) hbr).mp div
  exact (not_le_of_gt (by omega : r - i < p)) (Nat.le_of_dvd (by omega) hdiv)

end Characteristic

end KiwiLean.R401.PencilTaylor
