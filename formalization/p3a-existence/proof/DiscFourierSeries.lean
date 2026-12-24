import DiscFourierBound
namespace KiwiLean.P3a
open MeasureTheory AddCircle
open scoped BigOperators ComplexConjugate

theorem fourier_nat_pow {T : ℝ} (t : AddCircle T) (n : ℕ) :
    fourier (n:ℤ) t = (fourier 1 t)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,fourier_add,ih,pow_succ]

noncomputable def fourierPair {T : ℝ} (n : ℕ) (a : ℂ) : C(AddCircle T,ℂ) :=
  (a/2) • fourier (n:ℤ) + (conj a/2) • fourier (-(n:ℤ))

theorem fourierPair_bound {T : ℝ} [Fact (0<T)] (n : ℕ) (a : ℂ) :
    ‖fourierPair (T:=T) n a‖ ≤ ‖a‖ := by
  unfold fourierPair
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,fourier_norm,fourier_norm,mul_one,mul_one,
    norm_div,norm_div,Complex.norm_conj,Complex.norm_ofNat]
  ring

theorem fourierPair_eval {T : ℝ} (n : ℕ) (a : ℂ) (t : AddCircle T) :
    fourierPair n a t = (((a*(fourier 1 t)^n).re:ℝ):ℂ) := by
  rw [fourierPair,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.smul_apply]
  rw [fourier_neg, fourier_nat_pow]
  simp only [smul_eq_mul]
  have H (z : ℂ) : (z.re:ℂ) = (z+conj z)/2 := by
    apply Complex.ext <;> simp
  rw [H,map_mul]
  ring

theorem fourierPair_coeff_pos {T : ℝ} [Fact (0<T)] (n k : ℕ) (hk : 0<k) (a : ℂ) :
    fourierCoeff (fourierPair (T:=T) n a) (k:ℤ) = if n=k then a/2 else 0 := by
  classical
  have H (i : ℤ) (c : ℂ) : Integrable (fun t : AddCircle T => c*fourier i t) haarAddCircle :=
    (continuous_const.mul (fourier i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he := congrFun (fourierCoeff.add (H (n:ℤ) (a/2)) (H (-(n:ℤ)) (conj a/2))) (k:ℤ)
  change fourierCoeff (fourierPair n a) (k:ℤ) =
    fourierCoeff (fun t : AddCircle T => (a/2) * fourier (n:ℤ) t) (k:ℤ) +
      fourierCoeff (fun t : AddCircle T => (conj a/2)*fourier (-(n:ℤ)) t) (k:ℤ) at he
  rw [he,fourierCoeff.const_mul,fourierCoeff.const_mul,fourierCoeff_fourier,fourierCoeff_fourier]
  have hn : (-(n:ℤ)) ≠ (k:ℤ) := by omega
  rw [Pi.single_eq_of_ne hn.symm,mul_zero,add_zero]
  by_cases hh : n=k
  · subst n
    simp
  · have hh' : (k:ℤ)≠(n:ℤ) := by omega
    rw [Pi.single_eq_of_ne hh',mul_zero,ite_eq_right hh]

/-- A Taylor series for L on the disk yields a Bessel bound on every
finite positive slice, using only a uniform bound on the real part. -/
theorem discSeries_square_bound {L : ℂ→ℂ} {b : ℕ→ℂ} (hb : DiscSeries L b)
    (r M : ℝ) (hr : 0≤r) (hr1 : r<1) (hM : 0≤M)
    (hRe : ∀ z, ‖z‖=r → |(L z).re|≤M)
    (S : Finset ℕ) (hS : ∀ n∈S,0<n) :
    ∑ n∈S, ‖b n‖^2 * r^(2*n) ≤ 4*M^2 := by
  classical
  let : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
  let a (n : ℕ) := b n*(r:ℂ)^n
  let p (n : ℕ) := fourierPair (T:=1) n (a n)
  have hpa : Summable (fun n => ‖p n‖) :=
    ((hb (r:ℂ) (by rwa [Complex.norm_real,Real.norm_of_nonneg hr])).1).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => fourierPair_bound n (a n))
  let f : C(AddCircle (1:ℝ),ℂ) := ∑' n,p n
  have hfSum : HasSum p f := hpa.of_norm.hasSum
  have hfe (t : AddCircle (1:ℝ)) : f t = ((L ((r:ℂ)*fourier 1 t)).re:ℂ) := by
    have H := (ContinuousMap.evalCLM ℂ t).hasSum hfSum
    let z := (r:ℂ)*fourier 1 t
    have hzr : ‖z‖=r := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,fourier_apply,Circle.norm_coe,mul_one]
    have K := (Complex.ofRealCLM.comp Complex.reCLM).hasSum (hb z (hzr.symm ▸ hr1)).2
    have E (n : ℕ) : p n t = ((b n*z^n).re:ℂ) := by
      change fourierPair n (a n) t = _
      rw [fourierPair_eval]
      congr 2
      rw [show z=(r:ℂ)*fourier 1 t from rfl, mul_pow,←mul_assoc]
    change HasSum (fun n => p n t) (f t) at H
    simp_rw [E] at H
    exact H.unique K
  have hfM (t : AddCircle (1:ℝ)) : ‖f t‖≤M := by
    rw [hfe,Complex.norm_real,Real.norm_eq_abs]
    apply hRe
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,fourier_apply,Circle.norm_coe,mul_one]
  have hc (k : ℕ) (hk : 0<k) : fourierCoeff f (k:ℤ) = a k/2 := by
    have H := (fourierOnContinuous (T:=1) (k:ℤ)).hasSum hfSum
    change HasSum (fun n => fourierCoeff (p n) (k:ℤ)) (fourierCoeff f (k:ℤ)) at H
    simp_rw [show ∀ n, fourierCoeff (p n) (k:ℤ) = if n=k then a n/2 else 0 from
      fun n => fourierPair_coeff_pos n k hk (a n)] at H
    rw [←H.tsum_eq,tsum_eq_single k (fun n hn => ite_eq_right hn),ite_eq_left rfl]
  let e : ℕ ↪ ℤ := ⟨Int.ofNat,fun _ _ h => Int.ofNat.inj h⟩
  have H := finite_fourier_square_le f M hM hfM (S.map e)
  rw [Finset.sum_map] at H
  have He : ∑ n∈S, ‖fourierCoeff f (e n)‖^2 = (∑ n∈S, ‖b n‖^2 * r^(2*n))/4 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    rw [show e n=(n:ℤ) from rfl,hc n (hS n hn),norm_div,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg hr,Complex.norm_ofNat,Nat.mul_comm 2 n,pow_mul]
    ring
  rw [He] at H
  linarith

#print axioms discSeries_square_bound
end KiwiLean.P3a
