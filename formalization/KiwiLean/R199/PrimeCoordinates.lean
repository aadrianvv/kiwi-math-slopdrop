import KiwiLean.R199.ParitySpectrum
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Products of distinct factors as finite additive coordinates

For the smooth part of a subset of [N], exponents of every subset
product are at most N². Reduction of each exponent modulo N²+1
therefore loses no information. We use every coordinate up to the
cutoff, including the redundant composite ones.
-/

namespace KiwiLean.R199

open Finset
noncomputable section

def segment (N : ℕ) := Icc 1 N

def EqualParity (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, (∏ n ∈ S, n) = ∏ n ∈ T, n → S.card ≡ T.card [MOD 2]

def EqualLength (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, (∏ n ∈ S, n) = ∏ n ∈ T, n → S.card = T.card

theorem EqualLength.equalParity {A : Finset ℕ} (h : EqualLength A) : EqualParity A := by
  intro S hs T ht e
  rw [h S hs T ht e]

theorem EqualParity.mono {A B : Finset ℕ} (h : EqualParity A) (sub : B ⊆ A) : EqualParity B :=
  fun S hs T ht => h S (hs.trans sub) T (ht.trans sub)

structure Phase where
  value : ℕ → ℂ
  unit : ∀ n : ℕ, ‖value n‖ = 1
  mul : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → value (m*n) = value m * value n

def smooth (A : Finset ℕ) (Y : ℕ) := A.filter fun n => ∀ p ∈ n.primeFactors, p ≤ Y

@[simp] theorem card_segment (N : ℕ) : (segment N).card = N := by
  simp [segment, Nat.card_Icc]

theorem product_exponents {N : ℕ} {S : Finset ℕ} (sub : S ⊆ segment N) (p : ℕ) :
    (∏ n ∈ S, n).factorization p = ∑ n ∈ S, n.factorization p :=
  Nat.factorization_prod_apply fun _ hn => Nat.one_le_iff_ne_zero.mp (mem_Icc.mp (sub hn)).1

theorem product_ne_zero {N : ℕ} {S : Finset ℕ} (sub : S ⊆ segment N) :
    ∏ n ∈ S, n ≠ 0 := prod_ne_zero_iff.mpr fun _ hn => Nat.one_le_iff_ne_zero.mp (mem_Icc.mp (sub hn)).1

namespace PrimeCoordinates

abbrev Group (N Y : ℕ) := (segment Y) → ZMod (N*N+1)

def vector (N Y : ℕ) (n : ℕ) : Group N Y :=
  fun p => n.factorization p.val

private theorem exponent_bound {N : ℕ} {S : Finset ℕ} (sub : S ⊆ segment N) (p : ℕ) :
    (∏ n ∈ S, n).factorization p < N*N+1 := by
  rw [product_exponents sub]
  apply Nat.lt_succ_of_le
  calc
    _ ≤ ∑ _n ∈ S, N := by
      apply sum_le_sum
      intro n hn
      obtain ⟨lo, hi⟩ := mem_Icc.mp (sub hn)
      exact (Nat.factorization_lt p (Nat.one_le_iff_ne_zero.mp lo)).le.trans hi
    _ = S.card * N := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sub).trans_eq (card_segment N))

private theorem recover {N Y : ℕ} {S : Finset ℕ} (sub : S ⊆ segment N) (p : segment Y) :
    ((∑ n ∈ S, vector N Y n) p).val = (∏ n ∈ S, n).factorization p.val := by
  have v : (∑ n ∈ S, vector N Y n) p =
      ((∏ n ∈ S, n).factorization p.val : ZMod (N*N+1)) := by
    rw [Finset.sum_apply, product_exponents sub, Nat.cast_sum]
    rfl
  rw [v, ZMod.val_natCast, Nat.mod_eq_of_lt (exponent_bound sub p.val)]

private theorem outside {A S : Finset ℕ} {N Y p : ℕ} (sub : A ⊆ segment N)
    (hs : S ⊆ smooth A Y) (hp : p ∉ segment Y) :
    (∏ n ∈ S, n).factorization p = 0 := by
  rw [product_exponents ((hs.trans (filter_subset _ _)).trans sub)]
  refine sum_eq_zero fun n hn => ?_
  by_contra ne
  have mem : p ∈ n.primeFactors := Finsupp.mem_support_iff.mpr ne
  exact hp (mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp mem).1.pos, (mem_filter.mp (hs hn)).2 p mem⟩)

theorem compatible {A : Finset ℕ} {N : ℕ} (sub : A ⊆ segment N)
    (h : EqualParity A) (Y : ℕ) : ParitySpectrum.Compatible (smooth A Y) (vector N Y) := by
  intro S hs T ht eq
  have sa : S ⊆ A := hs.trans (filter_subset _ _)
  have ta : T ⊆ A := ht.trans (filter_subset _ _)
  have sn := sa.trans sub
  have tn := ta.trans sub
  apply h S sa T ta
  apply Nat.factorization_inj (product_ne_zero sn) (product_ne_zero tn)
  ext p
  by_cases hp : p ∈ segment Y
  · let i : segment Y := ⟨p,hp⟩
    exact (recover sn i).symm.trans ((congrArg (fun v : Group N Y => (v i).val) eq).trans
      (recover tn i))
  · rw [outside sub hs hp, outside sub ht hp]

def phase {N Y : ℕ} (χ : AddChar (Group N Y) ℂ) : Phase where
  value n := χ (vector N Y n)
  unit n := χ.norm_apply _
  mul m n hm hn := by
    have e : vector N Y (m*n) = vector N Y m + vector N Y n := by
      funext p
      simp only [vector, Nat.factorization_mul hm hn, Finsupp.add_apply, Pi.add_apply, Nat.cast_add]
    rw [e, AddChar.map_add_eq_mul]

theorem phase_energy {A : Finset ℕ} {N : ℕ} (sub : A ⊆ segment N)
    (h : EqualParity A) (Y : ℕ) :
    ∃ f : Phase, (∑ n ∈ smooth A Y, ‖1+f.value n‖^2) ≤
      8 * Y * Real.log ((N:ℝ)*N+1) := by
  obtain ⟨χ, bound⟩ := ParitySpectrum.phase_certificate (compatible sub h Y)
  refine ⟨phase χ, bound.trans_eq ?_⟩
  rw [Fintype.card_fun, Fintype.card_coe, card_segment, ZMod.card, Nat.cast_pow, Real.log_pow,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, mul_assoc]

end PrimeCoordinates
end
end KiwiLean.R199
