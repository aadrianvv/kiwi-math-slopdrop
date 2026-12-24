module

public import KiwiLean.R401.GradedPencil
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# R401 §3–4: the upper-degree charge

The spaces U_a form the increasing kernels of P^a on the input grade.
Multiplication by P^(a-1) has kernel U_(a-1) on U_a, so its image R_a
accounts for exactly the increment. Differentiating the moving kernel
shows V R_a ≤ R_(a+1). The natural-index reversal gives the original
two sums of equation (6).
-/

namespace KiwiLean.R401.PencilHighDegrees

open scoped BigOperators PowerSeries
open Module Finset KernelSection PencilFiltration PencilTaylor GradedPencil

noncomputable section

variable (K : Type*) {A ι κ : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The original increment space R_a = P^(a-1) U_a. -/
def residualImage (R : Submodule K A) (P : A) (a : ℕ) : Submodule K A :=
  (baseKernel K R P a).map (LinearMap.mulLeft K (P ^ (a - 1)))

theorem baseKernel_mono (R : Submodule K A) (P : A) : Monotone (baseKernel K R P) := by
  intro a b hab x hx
  refine ⟨hx.1, ?_⟩
  apply LinearMap.mem_ker.mpr
  exact pow_mul_eq_zero_of_le hab (LinearMap.mem_ker.mp hx.2)

private theorem baseKernel_zero (R : Submodule K A) (P : A) : baseKernel K R P 0 = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have hh : P ^ 0 * x = 0 := LinearMap.mem_ker.mp hx.2
  rw [pow_zero, one_mul] at hh
  exact (Submodule.mem_bot K).mpr hh

/-- Rank–nullity for the consecutive kernel quotient. -/
theorem residualImage_add_rank_previous [FiniteDimensional K A]
    (R : Submodule K A) (P : A) (a : ℕ) :
    finrank K (residualImage K R P (a + 1)) + finrank K (baseKernel K R P a) =
      finrank K (baseKernel K R P (a + 1)) := by
  let U := baseKernel K R P (a + 1)
  let F := (LinearMap.mulLeft K (P ^ a)).domRestrict U
  have image : F.range = residualImage K R P (a + 1) := by
    rw [show F = (LinearMap.mulLeft K (P ^ a)).domRestrict U from rfl, LinearMap.range_domRestrict,
      residualImage, Nat.add_sub_cancel]
  have kernel : F.ker.map U.subtype = baseKernel K R P a := by
    ext x
    constructor
    · rintro ⟨⟨y,hy⟩, hF,rfl⟩
      exact ⟨hy.1, hF⟩
    · intro hx
      refine ⟨⟨x, baseKernel_mono K R P (Nat.le_succ a) hx⟩, ?_, rfl⟩
      exact hx.2
  have kernelDim : finrank K F.ker = finrank K (baseKernel K R P a) := by
    rw [← Submodule.finrank_map_subtype_eq U, kernel]
  have rankNullity := LinearMap.finrank_range_add_finrank_ker F
  rw [image, kernelDim] at rankNullity
  exact rankNullity

/-- Natural-interval splitting, including an empty left interval. -/
private theorem sum_Icc_split (g : ℕ → ℕ) {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    (∑ l ∈ Finset.Icc a c, g l) =
      (∑ l ∈ Finset.Icc a b, g l) + ∑ l ∈ Finset.Icc (b + 1) c, g l := by
  have pieces : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have apart : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    apply Finset.disjoint_left.mpr
    intro l hl hr
    simp only [Finset.mem_Icc] at hl hr
    omega
  rw [pieces, Finset.sum_union apart]

/-- Reflect the natural indices around a fixed total; no truncated
subtraction is used outside the bounded interval. -/
private theorem sum_Icc_reflect (g : ℕ → ℕ) {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    (∑ l ∈ Finset.Icc a b, g (N - l)) = ∑ l ∈ Finset.Icc (N - b) (N - a), g l := by
  refine Finset.sum_bij (fun l _ => N - l) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro l hl
    have bounds := Finset.mem_Icc.mp hl
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro l hl l' hl' eq
    have bounds := Finset.mem_Icc.mp hl
    have bounds' := Finset.mem_Icc.mp hl'
    omega
  · intro l hl
    have bounds := Finset.mem_Icc.mp hl
    exact ⟨N-l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

theorem baseKernel_finrank_eq_sum_residualImages [FiniteDimensional K A]
    (R : Submodule K A) (P : A) (n : ℕ) :
    finrank K (baseKernel K R P n) = ∑ a ∈ Finset.Icc 1 n, finrank K (residualImage K R P a) := by
  induction n with
  | zero => simp [baseKernel_zero]
  | succ n ih =>
    rw [sum_Icc_split _ (by omega : 1 ≤ n + 1) (Nat.le_succ n), Finset.Icc_self,
      Finset.sum_singleton, ← ih]
    have h := residualImage_add_rank_previous K R P n
    omega

/-- The first Taylor coefficient is again in the fixed graded piece.
After the P^a identity, division by -a puts V R_a inside R_(a+1).
This is (4) from the actual regular-section theorem, not an assumed
invariance of the kernel slice. -/
theorem residualImage_mul_le_next_of_genericRank [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (V : Submodule K A) (P : A) {a : ℕ} (positive : 0 < a) (scalarNonzero : (a : K) ≠ 0)
    (rankGood : ∀ X ∈ V, (fractionMatrix (gradedPencilMatrix e f P X a)).rank ≤
      (matrixCoeff (gradedPencilMatrix e f P X a) 0).rank) :
    V * residualImage K R P a ≤ residualImage K R P (a + 1) := by
  apply Submodule.mul_le.mpr
  rintro X hX y ⟨w, hw, rfl⟩
  obtain ⟨u, hu, u0⟩ := graded_kernel_family_of_rank e f P X a (rankGood X hX) w hw
  obtain ⟨coefficient, killed⟩ := higher_pencil_coefficient P X u 1 positive hu.1
  have u1 : PowerSeries.coeff 1 u ∈ baseKernel K R P (a + 1) :=
    ⟨hu.2 1, LinearMap.mem_ker.mpr killed⟩
  have image : P ^ a * PowerSeries.coeff 1 u ∈ residualImage K R P (a + 1) :=
    ⟨PowerSeries.coeff 1 u, u1, by simp only [LinearMap.mulLeft_apply, Nat.add_sub_cancel]⟩
  have exponent : a - 1 + 1 = a := by omega
  rw [exponent, Nat.choose_one_right, pow_one, pow_one, u0] at coefficient
  have scalar : P ^ a * PowerSeries.coeff 1 u =
      (-(a : K)) • (X * (P ^ (a - 1) * w)) := by
    rw [coefficient, Algebra.smul_def, map_neg, map_natCast]
    ring
  rw [scalar] at image
  have unscaled := (residualImage K R P (a+1)).smul_mem (-(a : K))⁻¹ image
  rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr scalarNonzero), one_smul] at unscaled
  exact unscaled

private theorem residualImage_mul_powers_le (R V : Submodule K A) (P : A) {t h : ℕ}
    (transport : ∀ a, t ≤ a → a < h → V * residualImage K R P a ≤ residualImage K R P (a + 1)) :
    ∀ b, t + b ≤ h → residualImage K R P t * V ^ b ≤ residualImage K R P (t + b) := by
  intro b
  induction b with
  | zero =>
    intro _
    simp
  | succ b ih =>
    intro hb
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
    apply Submodule.mul_le.mpr
    intro y hy X hX
    rw [mul_comm]
    exact Submodule.mul_le.mp (transport (t+b) (by omega) (by omega))
      X hX y (ih (by omega) hy)

private theorem map_mulLeft_pow_le_product (W V : Submodule K A) {X : A} (hX : X ∈ V) (b : ℕ) :
    W.map (LinearMap.mulLeft K (X ^ b)) ≤ W * V ^ b := by
  have inPower : X ^ b ∈ V ^ b := by
    induction b with
    | zero =>
      rw [pow_zero, pow_zero]
      exact Submodule.one_le.mp le_rfl
    | succ b ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_mem_mul ih hX
  rintro y ⟨w, hw, rfl⟩
  change X ^ b * w ∈ W * V ^ b
  rw [mul_comm (X ^ b) w]
  exact Submodule.mul_mem_mul hw inPower

/-- The exact numerical profile used on either side of m, with the
common value at m represented using the residual image. -/
def certificateCounts (R : Submodule K A) (P X : A) (t m D l : ℕ) : ℕ :=
  if l < m then finrank K ((residualImage K R P t).map (LinearMap.mulLeft K (X ^ (m-l))))
  else finrank K (residualImage K R P (D + 1 - l))

/-- The high part of x, read in reverse, is exactly the first t kernel
increments, and the low part uses the powers of the one selected X. -/
theorem exact_degree_sum [FiniteDimensional K A] (R : Submodule K A) (P X : A)
    {i m t D : ℕ} (positive : 0 < t) (splitIndex : i + 1 ≤ m) (degree : D + 1 = m + t) :
    (∑ l ∈ Finset.Icc (i + 1) D, certificateCounts K R P X t m D l) =
      finrank K (baseKernel K R P t) +
        ∑ l ∈ Finset.Icc (i + 1) (m-1),
          finrank K ((residualImage K R P t).map (LinearMap.mulLeft K (X ^ (m-l)))) := by
  have mPositive : 0 < m := by omega
  have dm : m ≤ D := by omega
  rw [sum_Icc_split _ (by omega : i + 1 ≤ m-1+1) (by omega : m-1 ≤ D),
    show m-1+1=m by omega]
  have left : (∑ l ∈ Finset.Icc (i + 1) (m - 1), certificateCounts K R P X t m D l) =
      ∑ l ∈ Finset.Icc (i + 1) (m-1),
        finrank K ((residualImage K R P t).map (LinearMap.mulLeft K (X ^ (m-l)))) := by
    apply Finset.sum_congr rfl
    intro l hl
    have hlm : l < m := by have := (Finset.mem_Icc.mp hl).2; omega
    rw [certificateCounts, ite_eq_left hlm]
  have right : (∑ l ∈ Finset.Icc m D, certificateCounts K R P X t m D l) =
      finrank K (baseKernel K R P t) := by
    calc
      _ = ∑ l ∈ Finset.Icc m D, finrank K (residualImage K R P (D + 1 - l)) := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [certificateCounts, ite_eq_right (not_lt_of_ge (Finset.mem_Icc.mp hl).1)]
      _ = ∑ a ∈ Finset.Icc 1 t, finrank K (residualImage K R P a) := by
        rw [sum_Icc_reflect (fun a => finrank K (residualImage K R P a)) (N := D + 1)
          dm (Nat.le_succ D), show D + 1 - D = 1 by omega, show D + 1 - m = t by omega]
      _ = _ := (baseKernel_finrank_eq_sum_residualImages K R P t).symm
  rw [left, right, add_comm]

/-- Equation (6): exact kernel dimension, then the lower bound via all
products in the degree-one space V, then the bound via the selected X.
In a standard graded algebra V^(m-l) is the degree-(m-l) piece,
so the middle dimensions are precisely the manuscript's c_l. -/
theorem high_degree_bound [FiniteDimensional K A]
    (R V : Submodule K A) (P X : A) (hX : X ∈ V)
    {i m t h D : ℕ} (positive : 0 < t) (ht : t < h)
    (degree : D + 1 = m + t) (shift : h + i + 1 = D + 1)
    (transport : ∀ a, t ≤ a → a < h → V * residualImage K R P a ≤ residualImage K R P (a + 1)) :
    let middle := finrank K (baseKernel K R P t) +
      ∑ l ∈ Finset.Icc (i + 1) (m - 1),
        finrank K (residualImage K R P t * V ^ (m-l))
    finrank K (baseKernel K R P h) =
        (∑ a ∈ Finset.Icc 1 h, finrank K (residualImage K R P a)) ∧
      middle ≤ finrank K (baseKernel K R P h) ∧
      (∑ l ∈ Finset.Icc (i + 1) D, certificateCounts K R P X t m D l) ≤ middle := by
  have splitIndex : i + 1 ≤ m := by omega
  constructor
  · exact baseKernel_finrank_eq_sum_residualImages K R P h
  · constructor
    · have hSplit := sum_Icc_split (fun a => finrank K (residualImage K R P a))
        (by omega : 1 ≤ t + 1) ht.le
      rw [← baseKernel_finrank_eq_sum_residualImages K R P h,
        ← baseKernel_finrank_eq_sum_residualImages K R P t] at hSplit
      have reflected :
          (∑ l ∈ Finset.Icc (i + 1) (m - 1), finrank K (residualImage K R P t * V ^ (m-l))) =
            ∑ a ∈ Finset.Icc (t+1) h, finrank K (residualImage K R P t * V ^ (a-t)) := by
        let N := D + 1
        have shiftPower : ∀ l ∈ Finset.Icc (i + 1) (m - 1), m-l = (N-l)-t := by
          intro l hl; have := Finset.mem_Icc.mp hl; dsimp [N]; omega
        calc
          _ = ∑ l ∈ Finset.Icc (i + 1) (m - 1),
              finrank K (residualImage K R P t * V ^ ((N-l)-t)) := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [shiftPower l hl]
          _ = _ := by
            rw [sum_Icc_reflect (fun a => finrank K (residualImage K R P t * V ^ (a-t))) (N := N)
              (by omega : i+1 ≤ m-1) (by dsimp [N]; omega),
              show N-(m-1)=t+1 by dsimp [N]; omega, show N-(i+1)=h by dsimp [N]; omega]
      rw [reflected, hSplit]
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro a ha
      have haI := Finset.mem_Icc.mp ha
      have hpow := residualImage_mul_powers_le K R V P transport (a-t) (by omega)
      rw [show t + (a - t) = a by omega] at hpow
      exact Submodule.finrank_mono hpow
    · rw [exact_degree_sum K R P X positive splitIndex degree]
      apply Nat.add_le_add_left
      exact Finset.sum_le_sum fun l _ =>
        Submodule.finrank_mono (map_mulLeft_pow_le_product K (residualImage K R P t) V hX (m-l))

/-- The selected orders `h-t+1+k` run through the low degrees in
reverse order via `l=i-k`. -/
theorem exact_low_degree_sum [FiniteDimensional K A] (R : Submodule K A) (P X : A)
    {i m t h D : ℕ} (ht : t < h) (degree : D + 1 = m + t) (shift : h + i + 1 = D + 1) :
    (∑ l ∈ Finset.Icc 0 i, certificateCounts K R P X t m D l) =
      ∑ k ∈ Finset.range (i + 1),
        finrank K ((residualImage K R P t).map (LinearMap.mulLeft K (X ^ (h-t+1+k)))) := by
  let g := fun k : ℕ => finrank K ((residualImage K R P t).map (LinearMap.mulLeft K (X ^ (h-t+1+k))))
  have matching : ∀ l ∈ Finset.Icc 0 i, certificateCounts K R P X t m D l = g (i-l) := by
    intro l hl
    have bounds := Finset.mem_Icc.mp hl
    have low : l < m := by omega
    rw [certificateCounts, ite_eq_left low, show m-l = h-t+1+(i-l) by omega]
  calc
    _ = ∑ l ∈ Finset.Icc 0 i, g (i-l) := Finset.sum_congr rfl matching
    _ = ∑ k ∈ Finset.Icc (i-i) (i-0), g k := sum_Icc_reflect g (Nat.zero_le _) le_rfl
    _ = _ := by rw [Nat.sub_self, Nat.sub_zero, ← Nat.range_succ_eq_Icc_zero]

/-- The cost counts the low degrees twice and all other degrees once. -/
theorem cost_sum_split (x : ℕ → ℕ) {i D : ℕ} (hi : i ≤ D) :
    (∑ l ∈ Finset.Icc 0 D, x l) + (∑ l ∈ Finset.Icc 0 i, x l) =
      (∑ l ∈ Finset.Icc (i+1) D, x l) + 2 * (∑ l ∈ Finset.Icc 0 i, x l) := by
  rw [sum_Icc_split x (Nat.zero_le (i+1)) hi]
  omega

end

end KiwiLean.R401.PencilHighDegrees
