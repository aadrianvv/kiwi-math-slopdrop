module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.NumberTheory.SiegelsLemma
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace KiwiLean.Wave44_5.AffineOrbit

def orbitPair {R : Type*} [CommRing R] (q a b d : R) (n : ℕ) : R × R :=
  match n with
  | 0 => (a,b)
  | n+1 =>
    let (a',b') := orbitPair q a b d n
    let d' := d^((2:ℕ)^n)
    (a'^2, (q*a'-d')*b'+q*a'*d')

/-- Both coordinates have the same explicit denominator at depth n. -/
theorem orbitPair_represents {R K : Type*} [CommRing R] [Field K]
    (ι : R →+* K) {q a b d : R} (hd : ι d ≠ 0) (x y : ℕ → K)
    (hx : x 0 = ι a / ι d) (hy : y 0 = ι b / ι d)
    (xs : ∀ n, x (n+1) = x n ^ 2)
    (ys : ∀ n, y (n+1) = (ι q*x n-1)*y n+ι q*x n) (n : ℕ) :
    x n = ι (orbitPair q a b d n).1 / (ι d)^((2:ℕ)^n) ∧
    y n = ι (orbitPair q a b d n).2 / (ι d)^((2:ℕ)^n) := by
  induction n with
  | zero => simpa [orbitPair] using And.intro hx hy
  | succ n ih =>
    rw [xs,ys,ih.1,ih.2]
    simp only [orbitPair,map_pow,map_add,map_mul,map_sub]
    rw [pow_succ (2:ℕ),pow_mul]
    constructor
    · ring
    · have hdn : (ι d)^((2:ℕ)^n) ≠ 0 := pow_ne_zero _ hd
      field_simp


/-- The numerators and the common denominator grow at most exponentially in
2^n, uniformly for an embedding once its base bound C has been fixed. -/
theorem orbitPair_norm_bound {R K : Type*} [CommRing R] [NormedField K]
    (ι : R →+* K) {q a b d : R} {C : ℝ} (hq : 1 ≤ ‖ι q‖)
    (hA : ‖ι q‖*‖ι a‖+‖ι d‖ ≤ C) (hB : ‖ι b‖+‖ι d‖ ≤ C) (n : ℕ) :
    ‖ι q‖*‖ι (orbitPair q a b d n).1‖+‖ι d‖^((2:ℕ)^n) ≤ C^((2:ℕ)^n) ∧
    ‖ι (orbitPair q a b d n).2‖+‖ι d‖^((2:ℕ)^n) ≤ C^((2:ℕ)^n) := by
  induction n with
  | zero => simpa [orbitPair] using And.intro hA hB
  | succ n ih =>
    let A := ι (orbitPair q a b d n).1
    let B := ι (orbitPair q a b d n).2
    let D := (ι d)^((2:ℕ)^n)
    let T := C^((2:ℕ)^n)
    have hda : ‖D‖ = ‖ι d‖^((2:ℕ)^n) := by simp [D]
    have hA' : ‖ι q‖*‖A‖+‖D‖ ≤ T := by rw [hda]; exact ih.1
    have hB' : ‖B‖+‖D‖ ≤ T := by rw [hda]; exact ih.2
    simp only [orbitPair,map_pow,map_mul,map_add,map_sub,pow_succ (2:ℕ),pow_mul]
    rw [← hda]
    change ‖ι q‖*‖A^2‖+‖D‖^2 ≤ T^2 ∧
      ‖(ι q*A-D)*B+ι q*A*D‖+‖D‖^2 ≤ T^2
    constructor
    · rw [norm_pow]
      calc
        _ ≤ (‖ι q‖*‖A‖+‖D‖)^2 := by
          have h : ‖ι q‖ ≤ ‖ι q‖^2 := by nlinarith only [hq,mul_nonneg (norm_nonneg (ι q)) (sub_nonneg.mpr hq)]
          have hh := mul_le_mul_of_nonneg_right h (sq_nonneg ‖A‖)
          nlinarith only [hh, mul_nonneg (mul_nonneg (norm_nonneg (ι q)) (norm_nonneg A)) (norm_nonneg D)]
        _ ≤ T^2 := pow_le_pow_left₀ (by positivity) hA' 2
    · calc
        _ ≤ (‖ι q‖*‖A‖+‖D‖)*(‖B‖+‖D‖) := by
          have H := norm_add_le ((ι q*A-D)*B) (ι q*A*D)
          simp only [norm_mul] at H
          have H' := norm_sub_le (ι q*A) D
          rw [norm_mul] at H'
          have HB := mul_le_mul_of_nonneg_right H' (norm_nonneg B)
          linarith only [H,HB,show (‖ι q‖*‖A‖+‖D‖)*(‖B‖+‖D‖) =
            (‖ι q‖*‖A‖+‖D‖)*‖B‖+‖ι q‖*‖A‖*‖D‖+‖D‖^2 by ring]
        _ ≤ T^2 := by
          rw [pow_two]
          exact mul_le_mul hA' hB' (by positivity) ((by positivity : 0 ≤ ‖ι q‖*‖A‖+‖D‖).trans hA')

#print axioms orbitPair_represents
#print axioms orbitPair_norm_bound


open scoped BigOperators
open PowerSeries

/-- A nonzero integer bivariate coefficient array with quadratically many
vanishing coefficients after substituting an integral formal series for Y.
Only existence, not a bound on the auxiliary's coefficient heights, is needed. -/
theorem auxiliary_array (f : PowerSeries ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ c : Fin (m+1) × Fin (m+1) → ℤ, c ≠ 0 ∧
      ∀ n < m*m, (PowerSeries.coeff n)
        (∑ p, PowerSeries.C (c p) * PowerSeries.X^p.1.val * f^p.2.val) = 0 := by
  let I := Fin (m+1) × Fin (m+1)
  let A : Matrix (Fin (m*m)) I ℤ :=
    fun n p => (PowerSeries.coeff n.val) ((PowerSeries.X:PowerSeries ℤ)^p.1.val * f^p.2.val)
  have hdim : Fintype.card (Fin (m*m)) < Fintype.card I := by
    simp [I]
    nlinarith
  have hn : 0 < Fintype.card (Fin (m*m)) := by simpa using Nat.mul_pos hm hm
  obtain ⟨c,hc,hAs,_⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hdim hn
  refine ⟨c,hc,fun n hn => ?_⟩
  have H := congrFun hAs (⟨n,hn⟩ : Fin (m*m))
  simpa only [map_sum,mul_assoc,PowerSeries.coeff_C_mul,Matrix.mulVec,dotProduct,A,
    Pi.zero_apply,mul_comm (c _)] using H

#print axioms auxiliary_array


def numeratorEval {R : Type*} [CommRing R] {m : ℕ} (a b d : R)
    (c : Fin (m+1) × Fin (m+1) → ℤ) : R :=
  ∑ p, (c p:R) * (a^p.1.val*d^(m-p.1.val)) * (b^p.2.val*d^(m-p.2.val))

theorem numeratorEval_eq {R K : Type*} [CommRing R] [Field K]
    (ι : R →+* K) {m : ℕ} (a b : R) {d : R} (hd : ι d ≠ 0)
    (c : Fin (m+1) × Fin (m+1) → ℤ) :
    ι (numeratorEval a b d c) = (ι d)^(2*m) *
      ∑ p, (c p:K)*(ι a / ι d)^p.1.val*(ι b / ι d)^p.2.val := by
  simp only [numeratorEval,map_sum,map_mul,map_pow,map_intCast,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hx : p.1.val + (m-p.1.val) = m := by omega
  have hy : p.2.val + (m-p.2.val) = m := by omega
  have he : 2*m = p.1.val + (m-p.1.val) + (p.2.val + (m-p.2.val)) := by omega
  nth_rw 1 [he]
  simp only [pow_add,div_pow]
  field_simp

theorem numeratorEval_norm_le {R K : Type*} [CommRing R] [NormedField K]
    (ι : R →+* K) {m : ℕ} (a b d : R) {T : ℝ} (hT : 0 ≤ T)
    (ha : ‖ι a‖ ≤ T) (hb : ‖ι b‖ ≤ T) (hd : ‖ι d‖ ≤ T)
    (c : Fin (m+1) × Fin (m+1) → ℤ) :
    ‖ι (numeratorEval a b d c)‖ ≤ (∑ p, ‖(c p:K)‖)*T^(2*m) := by
  simp only [numeratorEval,map_sum,map_mul,map_pow,map_intCast]
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro p _
  simp only [norm_mul,norm_pow]
  have hx : p.1.val + (m-p.1.val) = m := by omega
  have hy : p.2.val + (m-p.2.val) = m := by omega
  have ha' : ‖ι a‖^p.1.val * ‖ι d‖^(m-p.1.val) ≤ T^m := by
    have H := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha p.1.val)
      (pow_le_pow_left₀ (norm_nonneg _) hd (m-p.1.val)) (by positivity) (pow_nonneg hT _)
    rwa [← pow_add, hx] at H
  have hb' : ‖ι b‖^p.2.val * ‖ι d‖^(m-p.2.val) ≤ T^m := by
    have H := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb p.2.val)
      (pow_le_pow_left₀ (norm_nonneg _) hd (m-p.2.val)) (by positivity) (pow_nonneg hT _)
    rwa [← pow_add, hy] at H
  rw [two_mul, pow_add]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha' hb' (by positivity) (pow_nonneg hT _))
    (norm_nonneg _)

#print axioms numeratorEval_eq
#print axioms numeratorEval_norm_le


open scoped NumberField

/-- Fixed-field lower bound using the nonzero integer field norm. -/
theorem norm_integer_lower {K : Type*} [Field K] [NumberField K]
    (j : K →ₐ[ℚ] ℂ) {u : 𝓞 K} (hu : (u:K) ≠ 0)
    {T : ℝ} (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (u:K)‖ ≤ T) :
    1 ≤ ‖j (u:K)‖ * T^(Fintype.card (K →ₐ[ℚ] ℂ)-1) := by
  classical
  let z := Algebra.norm ℤ u
  have he : (z:ℚ) = Algebra.norm ℚ (u:K) := Algebra.coe_norm_int u
  have hz : z ≠ 0 := by
    intro hz
    have hzn : Algebra.norm ℚ (u:K) = 0 := he.symm.trans (by exact_mod_cast hz)
    exact (Algebra.norm_ne_zero_iff.mpr hu) hzn
  have hnorm : (1:ℝ) ≤ ‖(z:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hz
  have hprod : (z:ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (u:K) := by
    have hh : (z:ℂ) = ((z:ℚ):ℂ) := by norm_cast
    rw [hh, he]
    exact Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K) (E := ℂ) _
  rw [hprod, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at hnorm
  refine hnorm.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc
    _ ≤ ∏ _ ∈ (Finset.univ.erase j), T :=
      Finset.prod_le_prod₀ (f := fun σ : K →ₐ[ℚ] ℂ => ‖σ (u:K)‖)
        (g := fun _ => T) (fun _ _ => norm_nonneg _) (fun σ _ => h σ)
    _ = _ := by simp

#print axioms norm_integer_lower


/-- The arithmetic comparison needed for the affine Mahler argument.
This bounds the auxiliary evaluation below whenever it is nonzero,
with exponential rate linear in its degree bound. -/
theorem affine_arithmetic_lower {K : Type*} [Field K] [NumberField K]
    (j : K →ₐ[ℚ] ℂ) {q : ℕ} (hq : 1 ≤ q) {a b d : 𝓞 K} (hd : j (d:K) ≠ 0)
    {C : ℝ} (hC : 1 ≤ C)
    (hA : ∀ σ : K →ₐ[ℚ] ℂ, q*‖σ (a:K)‖+‖σ (d:K)‖ ≤ C)
    (hB : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (b:K)‖+‖σ (d:K)‖ ≤ C)
    (x y : ℕ → ℂ) (hx : x 0 = j (a:K) / j (d:K)) (hy : y 0 = j (b:K) / j (d:K))
    (xs : ∀ n, x (n+1) = x n ^ 2)
    (ys : ∀ n, y (n+1) = ((q:ℂ)*x n-1)*y n+(q:ℂ)*x n)
    {m : ℕ} (c : Fin (m+1) × Fin (m+1) → ℤ) (n : ℕ)
    (hnz : ∑ p, (c p:ℂ)*(x n)^p.1.val*(y n)^p.2.val ≠ 0) :
    let S : ℝ := ∑ p, ‖(c p:ℂ)‖
    let D := Fintype.card (K →ₐ[ℚ] ℂ)
    1 ≤ ‖∑ p, (c p:ℂ)*(x n)^p.1.val*(y n)^p.2.val‖ *
      (S^(D-1) * (C^((2:ℕ)^n))^(2*m*D)) := by
  classical
  intro S D
  let T := C^((2:ℕ)^n)
  have hT : 0 ≤ T := pow_nonneg (by linarith) _
  let A := (orbitPair (q:𝓞 K) a b d n).1
  let B := (orbitPair (q:𝓞 K) a b d n).2
  let E := d^((2:ℕ)^n)
  let u := numeratorEval A B E c
  let emb (σ : K →ₐ[ℚ] ℂ) : 𝓞 K →+* ℂ := σ.toRingHom.comp (algebraMap (𝓞 K) K)
  have ec (σ : K →ₐ[ℚ] ℂ) (r : 𝓞 K) : emb σ r = σ (r:K) := rfl
  have eq (σ : K →ₐ[ℚ] ℂ) : emb σ (q:𝓞 K) = (q:ℂ) := map_natCast _ _
  have oq (σ : K →ₐ[ℚ] ℂ) : 1 ≤ ‖emb σ (q:𝓞 K)‖ := by
    rw [eq, Complex.norm_natCast]; exact_mod_cast hq
  have hb (σ : K →ₐ[ℚ] ℂ) :
      ‖emb σ A‖ ≤ T ∧ ‖emb σ B‖ ≤ T ∧ ‖emb σ E‖ ≤ T := by
    have H := orbitPair_norm_bound (emb σ) (a := a) (b := b) (d := d) (oq σ)
      (by rw [eq,Complex.norm_natCast]; exact hA σ)
      (hB σ) n
    change ‖emb σ (q:𝓞 K)‖*‖emb σ A‖ + _ ≤ T ∧ ‖emb σ B‖ + _ ≤ T at H
    have he : ‖emb σ E‖ = ‖emb σ d‖^((2:ℕ)^n) := by simp [E]
    rw [← he] at H
    have hmul := le_mul_of_one_le_left (norm_nonneg (emb σ A)) (oq σ)
    exact ⟨by linarith [H.1,norm_nonneg (emb σ E)], by linarith [H.2,norm_nonneg (emb σ E)],
      by linarith [H.2,norm_nonneg (emb σ B)]⟩
  have hbound (σ : K →ₐ[ℚ] ℂ) : ‖σ (u:K)‖ ≤ S*T^(2*m) := by
    exact numeratorEval_norm_le (emb σ) A B E hT (hb σ).1 (hb σ).2.1 (hb σ).2.2 c
  have hEd : emb j E ≠ 0 := by
    rw [show emb j E = (emb j d)^((2:ℕ)^n) by simp [E]]
    exact pow_ne_zero _ hd
  have repr := orbitPair_represents (emb j) (q := (q:𝓞 K)) hd x y hx hy xs
    (by simpa only [eq] using ys) n
  have repr' : x n = emb j A / emb j E ∧ y n = emb j B / emb j E := by
    simpa only [E,map_pow] using repr
  have he := numeratorEval_eq (emb j) A B hEd c
  rw [← repr'.1, ← repr'.2] at he
  have hune : (u:K) ≠ 0 := by
    intro h
    change j (u:K) = _ at he
    rw [h,map_zero] at he
    exact (mul_ne_zero (pow_ne_zero _ hEd) hnz) he.symm
  have lower := norm_integer_lower j hune hbound
  change emb j u = _ at he
  change 1 ≤ ‖emb j u‖ * _ at lower
  rw [he,norm_mul,norm_pow] at lower
  have hle : ‖emb j E‖^(2*m) ≤ T^(2*m) :=
    pow_le_pow_left₀ (norm_nonneg _) (hb j).2.2 _
  have hD : 1 ≤ D := Fintype.card_pos_iff.mpr ⟨j⟩
  calc
    1 ≤ _ := lower
    _ ≤ (T^(2*m) * ‖∑ p, (c p:ℂ)*(x n)^p.1.val*(y n)^p.2.val‖) *
         (S*T^(2*m))^(D-1) := by gcongr
    _ = _ := by
      rw [mul_pow,← pow_mul]
      have hsum : 2*m+2*m*(D-1) = 2*m*D := by
        conv_rhs => rw [show D = (D-1)+1 by omega, Nat.mul_add, Nat.mul_one, add_comm]
      rw [← hsum, pow_add]
      ring

#print axioms affine_arithmetic_lower

end KiwiLean.Wave44_5.AffineOrbit
