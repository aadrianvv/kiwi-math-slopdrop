import CosetProjection
import Mathlib.Data.Nat.Factorization.Basic
namespace KiwiLean.P3a
open scoped BigOperators

theorem powers_of_prime_valuation_ray {ι : Type*} (w : ι→ℕ)
    (S : Finset ℕ) (u : S→ℤ) (k : ι→ℕ)
    (hw : ∀ i,w i≠0) (hS : ∀ p∈S,p.Prime)
    (hcover : ∀ i,(w i).primeFactors⊆S)
    (hu : ∀ p, 0≤u p) (hpos : ∃ p,0<u p)
    (hval : ∀ (i : ι) (p : S), ((w i).factorization p.val : ℤ)=(k i : ℤ)*u p)
    : ∃ b : ℕ, 1<b ∧ ∀ i,w i=b^(k i) := by
  let b := ∏ p : S, p.val ^ (u p).toNat
  have bpos : 1 < b := by
    obtain ⟨p,hp⟩ := hpos
    have H := Finset.single_le_prod (f:=fun q : S=>q.val^(u q).toNat)
      (fun q _=>Nat.one_le_pow _ _ (hS q.val q.property).pos) (Finset.mem_univ p)
    have hpp : 1<p.val^(u p).toNat := one_lt_pow₀ (hS p.val p.property).one_lt (by omega)
    exact hpp.trans_le H
  refine ⟨b,bpos,fun i=>?_⟩
  have bfact : w i = ∏ p : S, p.val ^ (w i).factorization p.val := by
    calc
      w i = ∏ p ∈ (w i).primeFactors,p^(w i).factorization p :=
        Nat.prod_primeFactors_pow_factorization (hw i)
      _ = ∏ p∈S,p^(w i).factorization p := by
        apply Finset.prod_subset (hcover i)
        intro p hp hnp
        rw [show (w i).factorization p=0 from Finsupp.notMem_support_iff.mp hnp,pow_zero]
      _ = _ := (Finset.prod_attach S (fun p=>p^(w i).factorization p)).symm
  rw [bfact]
  unfold b
  rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  rw [←pow_mul]
  have H := hval i p
  have e : (u p : ℤ)=((u p).toNat : ℤ) := (Int.toNat_of_nonneg (hu p)).symm
  rw [e,←Int.natCast_mul] at H
  rw [Nat.cast_inj.mp H,Nat.mul_comm]

/-- The arithmetic input to the affine valuation argument: an eventually
representable sequence of all sufficiently large integers has no common
prime divisor among its coefficients. -/
theorem zero_valuation_of_eventual_representability {ι : Type*} [Fintype ι]
    (w : ι→ℕ) (N : ℕ) (hrep : ∀ n≥N, ∃ x : ι→ℕ, (∑ i,w i*x i)=n)
    {p : ℕ} (hp : p.Prime) : ∃ i,(w i).factorization p=0 := by
  by_contra hn
  push Not at hn
  have E (i : ι) : p∣w i := Nat.dvd_of_factorization_pos (hn i)
  have hN : N≤p*(N+1)+1 := by
    have := Nat.le_mul_of_pos_left (N+1) hp.pos
    omega
  obtain ⟨x,hx⟩ := hrep (p*(N+1)+1) hN
  have hdiv : p∣(∑ i,w i*x i) := Finset.dvd_sum (fun i _=>dvd_mul_of_dvd_left (E i) _)
  rw [hx] at hdiv
  have he : p∣1 := (Nat.dvd_add_iff_right (dvd_mul_right p (N+1))).mpr hdiv
  exact hp.ne_one (Nat.dvd_one.mp he)

/-- If the weight polynomial has a factor confined to one nonnegative
valuation direction and accounting for its full value at one, all actual
weights are powers of the base given by that direction, and one weight is 1. -/
theorem common_base_of_valuation_factor {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (S : Finset ℕ) (u : S→ℤ)
    (hw : ∀ i,w i≠0) (hS : ∀ p∈S,p.Prime)
    (hcover : ∀ i,(w i).primeFactors⊆S)
    (hu : ∀ p, 0≤u p) (hpos : ∃ p,0<u p)
    (N : ℕ) (hrep : ∀ n≥N, ∃ x : ι→ℕ, (∑ i,w i*x i)=n)
    (L K : MonoidAlgebra ℤ (Multiplicative (S→ℤ)))
    (hf : (∑ i, MonoidAlgebra.single (Multiplicative.ofAdd
      (fun p : S=>((w i).factorization p.val:ℤ))) (1:ℤ))=L*K)
    (hl : ∀ a∈L.coeff.support, Multiplicative.toAdd a∈AddSubgroup.zmultiples u)
    (hmass : (∑ a∈L.coeff.support,L.coeff a)=(Fintype.card ι:ℤ)) :
    ∃ (b : ℕ) (i0 : ι) (k : ι→ℕ), 1<b ∧ k i0=0 ∧ ∀ i,w i=b^(k i) := by
  let v (i : ι) (p : S) : ℤ := (w i).factorization p.val
  have hv (i : ι) (p : S) : 0≤v i p := Int.natCast_nonneg _
  have g (p : S) : ∃ i,v i p=0 := by
    obtain ⟨i,hi⟩ := zero_valuation_of_eventual_representability w N hrep (hS p.val p.property)
    exact ⟨i,by simp [v,hi]⟩
  obtain ⟨i0,k,hzero,hval⟩ := valuation_powers_of_single_direction_factor v u hu hv g L K hf hl hmass
  obtain ⟨b,hb,hpow⟩ := powers_of_prime_valuation_ray w S u k hw hS hcover hu hpos hval
  exact ⟨b,i0,k,hb,hzero,hpow⟩

#print axioms powers_of_prime_valuation_ray
#print axioms common_base_of_valuation_factor
end KiwiLean.P3a
