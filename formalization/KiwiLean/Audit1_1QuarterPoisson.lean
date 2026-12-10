module

public import KiwiLean.Audit1_1Sampling
public import KiwiLean.Audit1_1Shells
import KiwiLean.Audit1_1Modulation
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The four signed quarter-frequency samples of the negative-one moment. -/

@[expose] public section
namespace KiwiLean.Audit1_1

private def quarterMode (b c : Bool) : ℤ×ℤ :=
  (if b then -2 else 2, if c then -2 else 2)

private def reflectInt (b : Bool) : ℤ ≃ ℤ :=
  if b then Equiv.neg ℤ else Equiv.refl ℤ

private def reflectMode (b c : Bool) : (ℤ×ℤ) ≃ (ℤ×ℤ) :=
  (reflectInt b).prodCongr (reflectInt c)

private theorem reflectInt_sign (b : Bool) (k : ℤ) :
    (-1:ℂ)^(reflectInt b k) = (-1:ℂ)^k := by
  cases b
  · rfl
  · change (-1:ℂ)^(-k) = (-1:ℂ)^k
    rw [← inv_zpow', inv_neg_one]

private theorem reflectMode_radius (b c : Bool) (a : ℤ×ℤ) :
    modeRadius (quarterMode b c) (reflectMode b c a) = quarterRadius a := by
  cases b <;> cases c <;>
    simp only [modeRadius, quarterMode, reflectMode, reflectInt, Equiv.prodCongr_apply,
      Equiv.neg_apply, Bool.false_eq_true, ite_false, ite_true,
      quarterRadius, Int.cast_neg]
  all_goals congr 1
  all_goals norm_num
  all_goals ring

private theorem sampledFrequency_reflect (j n : ℕ) (b c : Bool) (a : ℤ×ℤ) :
    sampledFrequency j n (quarterMode b c) (reflectMode b c a) =
      (-1:ℂ)^(a.1+a.2) * (diskTransform j n (quarterRadius a):ℂ) := by
  rw [sampledFrequency, reflectMode_radius]
  have hne : (-1:ℂ) ≠ 0 := by norm_num
  change (-1:ℂ)^(reflectInt b a.1+reflectInt c a.2) * (diskTransform j n (quarterRadius a):ℂ) = _
  simp only [zpow_add₀ hne, reflectInt_sign]

private theorem quarterMode_tsum (P : ShiftedDiskPoisson) {j n : ℕ}
    (hj : 1 ≤ j) (hj' : j ≤ 4) (hn : 9500 ≤ n) (b c : Bool) :
    (∑' a, spatialMode (quarterMode b c) a * (latticeDiskPower j n a:ℂ)) =
      ∑' a : ℤ×ℤ, (-1:ℂ)^(a.1+a.2)*(diskTransform j n (quarterRadius a):ℂ) := by
  have h₁ : (quarterMode b c).1 % 8 ≠ 0 := by cases b <;> cases c <;> decide
  have h₂ : (quarterMode b c).2 % 8 ≠ 0 := by cases b <;> cases c <;> decide
  rw [← (P j n hj hj' hn _ h₁ h₂).tsum_eq]
  rw [← (reflectMode b c).tsum_eq (sampledFrequency j n (quarterMode b c))]
  exact tsum_congr (sampledFrequency_reflect j n b c)

private theorem grid8Exp_eq_mode1 (s a : ℤ) :
    grid8Exp ((s:ℝ)*((a:ℝ)+1/2)) = mode1 s a := by
  have h : 2*Real.pi*((s:ℝ)*((a:ℝ)+1/2))/8 =
      2*Real.pi*(s:ℝ)*((a:ℝ)+1/2)/8 := by ring
  rw [grid8Exp, mode1, h]

private theorem neg_one_phase_modes (u : ℤ) :
    (-1:ℂ)^triangularInt u = (mode1 2 u + mode1 (-2) u)/(Real.sqrt 2:ℂ) := by
  rw [← grid8Exp_eq_mode1 2 u, ← grid8Exp_eq_mode1 (-2) u]
  simpa only [Int.cast_ofNat, Int.cast_neg] using neg_one_phase_exp u

private theorem latticePhase_neg_one_modes (a : ℤ×ℤ) :
    latticePhase (-1) a =
      (spatialMode (quarterMode false false) a + spatialMode (quarterMode false true) a +
        spatialMode (quarterMode true false) a + spatialMode (quarterMode true true) a) / 2 := by
  have hs : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [latticePhase_eq_zpow]
  change (-1:ℂ)^(triangularInt a.1 + triangularInt a.2) = _
  rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0), neg_one_phase_modes, neg_one_phase_modes,
    div_mul_div_comm, ← pow_two, hs]
  simp only [spatialMode, quarterMode, Bool.false_eq_true, ite_false, ite_true]
  ring

/-- Four equal Fourier samples of the shifted disk supply the negative-one moment. -/
theorem quarter_poisson (P : ShiftedDiskPoisson) {j n : ℕ}
    (hj : 1 ≤ j) (hj' : j ≤ 4) (hn : 9500 ≤ n) :
    triangularMoment (-1) j n =
      ((∑' a : ℤ×ℤ, (-1:ℝ)^(a.1+a.2)*diskTransform j n (quarterRadius a)/2^(j+1) : ℝ):ℂ) := by
  let g (b c : Bool) (a : ℤ×ℤ) :=
    spatialMode (quarterMode b c) a * (latticeDiskPower j n a:ℂ)
  have hg (b c : Bool) : Summable (g b c) :=
    summable_weighted_latticeDiskPower hj n (spatialMode (quarterMode b c))
  have hsum :
      (∑' a, latticePhase (-1) a * (latticeDiskPower j n a:ℂ)) =
        ((∑' a, g false false a) + (∑' a, g false true a) +
          (∑' a, g true false a) + (∑' a, g true true a))/2 := by
    have he :
        (∑' a, latticePhase (-1) a * (latticeDiskPower j n a:ℂ)) =
          ∑' a, (g false false a + g false true a + g true false a + g true true a)/2 := by
      apply tsum_congr
      intro a
      rw [latticePhase_neg_one_modes]
      unfold g
      ring
    rw [he, tsum_div_const,
      (((hg false false).add (hg false true)).add (hg true false)).tsum_add (hg true true),
      ((hg false false).add (hg false true)).tsum_add (hg true false),
      (hg false false).tsum_add (hg false true)]
  have hq (b c : Bool) :
      (∑' a, g b c a) =
        ∑' a : ℤ×ℤ, (-1:ℂ)^(a.1+a.2)*(diskTransform j n (quarterRadius a):ℂ) :=
    quarterMode_tsum P hj hj' hn b c
  rw [triangularMoment_eq_bilateral (-1) hj, hsum, hq, hq, hq, hq,
    Complex.ofReal_tsum]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat, tsum_div_const, pow_succ]
  field_simp
  ring

end KiwiLean.Audit1_1

#print axioms KiwiLean.Audit1_1.quarter_poisson
