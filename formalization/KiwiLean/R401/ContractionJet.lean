module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# R401: the first-order contraction step

The two coordinates of a jet are its constant and linear terms.
This formalizes the differentiated kernel equation in §2 and the
resulting inclusion of kernel slices. The existence of a first-order
lift is an explicit hypothesis, not a proved constant-rank theorem.
-/

namespace KiwiLean.R401.ContractionJet

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Action of X + zY on the constant and linear terms, modulo z². -/
def firstJet (X Y : Module.End K V) (w : V × V) : V × V :=
  (X w.1, Y w.1 + X w.2)

private theorem commutesApplied {X Y : Module.End K V} (h : Commute X Y) (v : V) :
    X (Y v) = Y (X v) :=
  congrArg (fun T : Module.End K V => T v) h.eq

private theorem applyPowSucc (X : Module.End K V) (n : ℕ) (v : V) :
    (X ^ (n + 1)) v = X ((X ^ n) v) := by
  rw [pow_succ', Module.End.mul_apply]

/-- The coefficient of z in (X + zY)^a g(z), for commuting contractions.
In particular its second term is a copies of Y applied after a-1 copies of X. -/
theorem firstJet_iterate {X Y : Module.End K V} (commute : Commute X Y) (a : ℕ) (w : V × V) :
    (firstJet X Y)^[a] w =
      ((X ^ a) w.1, (X ^ a) w.2 + (a : K) • Y ((X ^ (a - 1)) w.1)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, firstJet]
    by_cases ha : a = 0
    · subst a
      simp [add_comm]
    · apply Prod.ext
      · exact (applyPowSucc X a w.1).symm
      · change Y ((X ^ a) w.1) +
          X ((X ^ a) w.2 + (a : K) • Y ((X ^ (a - 1)) w.1)) =
          (X ^ (a + 1)) w.2 + ((a + 1 : ℕ) : K) • Y ((X ^ (a + 1 - 1)) w.1)
        rw [map_add, map_smul, commutesApplied commute, ← applyPowSucc X a w.2,
          ← applyPowSucc X (a - 1) w.1, show a - 1 + 1 = a by omega, Nat.add_sub_cancel,
          Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel

/-- If a kernel lift has zero constant and first-order output, contracting its
constant term lands in the next contracted image and is still killed by X.
The scalar hypothesis is exactly the cancellation needed for this degree. -/
theorem contraction_from_firstJet_kernel {X Y : Module.End K V}
    (commute : Commute X Y) (R : Submodule K V) {a : ℕ} (ha : 0 < a) (scalarNonzero : (a : K) ≠ 0)
    {g0 g1 : V} (liftDerivative : g1 ∈ R) (kernelJet : (firstJet X Y)^[a] (g0, g1) = (0, 0)) :
    Y ((X ^ (a - 1)) g0) ∈ R.map (X ^ a) ∧ X (Y ((X ^ (a - 1)) g0)) = 0 := by
  rw [firstJet_iterate commute] at kernelJet
  have firstZero : (X ^ a) g0 = 0 := congrArg Prod.fst kernelJet
  have secondZero : (X ^ a) g1 + (a : K) • Y ((X ^ (a - 1)) g0) = 0 :=
    congrArg Prod.snd kernelJet
  constructor
  · apply Submodule.mem_map.mpr
    refine ⟨(-((a : K)⁻¹)) • g1, R.smul_mem _ liftDerivative, ?_⟩
    have cancelled :
        (X ^ a) ((-((a : K)⁻¹)) • g1) - Y ((X ^ (a - 1)) g0) = 0 := by
      simpa only [smul_add, smul_zero, smul_smul, neg_mul, inv_mul_cancel₀ scalarNonzero, neg_one_smul,
        sub_eq_add_neg, map_smul] using congrArg (fun u : V => (-((a : K)⁻¹)) • u) secondZero
    exact sub_eq_zero.mp cancelled
  · rw [commutesApplied commute, ← applyPowSucc X (a - 1) g0, show a - 1 + 1 = a by omega, firstZero,
      map_zero]

/-- The original kernel-slice inclusion, conditional on exactly the local
first-order kernel lifts furnished by the manuscript's constant-rank
argument. This statement does not assert existence of those lifts. -/
theorem contracts_kernel_slice {X Y : Module.End K V} (commute : Commute X Y)
    (R : Submodule K V) {a : ℕ} (ha : 0 < a) (scalarNonzero : (a : K) ≠ 0)
    (firstOrderLift : ∀ g0 ∈ R, (X ^ a) g0 = 0 →
      ∃ g1 ∈ R, (firstJet X Y)^[a] (g0, g1) = (0, 0)) :
    R.map (X ^ (a - 1)) ⊓ LinearMap.ker X ≤ (R.map (X ^ a) ⊓ LinearMap.ker X).comap Y := by
  intro u hu
  obtain ⟨g0, hg0, rfl⟩ := Submodule.mem_map.mp hu.1
  have killed : (X ^ a) g0 = 0 := by
    rw [← show a - 1 + 1 = a by omega, applyPowSucc]
    exact LinearMap.mem_ker.mp hu.2
  obtain ⟨g1, hg1, hj⟩ := firstOrderLift g0 hg0 killed
  obtain ⟨landsInImage, landsInKernel⟩ :=
    contraction_from_firstJet_kernel commute R ha scalarNonzero hg1 hj
  exact ⟨landsInImage, LinearMap.mem_ker.mpr landsInKernel⟩

/-- The scalar cancellation required in the characteristic-zero case. -/
theorem contraction_scalar_nonzero_charZero [CharZero K] {a : ℕ} (ha : 0 < a) :
    (a : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr ha.ne'

/-- The same cancellation if the characteristic exceeds the socle degree
and the positive contraction length is at most that degree. -/
theorem contraction_scalar_nonzero_of_char_gt {p a d : ℕ} [CharP K p]
    (ha : 0 < a) (had : a ≤ d) (hdp : d < p) : (a : K) ≠ 0 := by
  intro hz
  have hp := Nat.le_of_dvd ha ((CharP.cast_eq_zero_iff K p a).mp hz)
  exact (not_le_of_gt (had.trans_lt hdp)) hp

end KiwiLean.R401.ContractionJet
