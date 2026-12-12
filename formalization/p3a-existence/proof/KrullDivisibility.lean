import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations
namespace KiwiLean.P3a

/-- A fixed prime divisor observed modulo every power of a proper ideal
already divides in the Noetherian ring. -/
theorem dvd_of_approx_mod_powers {R : Type*} [CommRing R] [IsNoetherianRing R]
    (v a : R) (hv : Prime v) (I : Ideal R) (hI : I≠⊤)
    (hvi : v∈I) (h : ∀ n : ℕ, ∃ t : R, a-v*t∈I^n) : v∣a := by
  let J := Ideal.span ({v}:Set R)
  have hJ : J.IsPrime := (Ideal.span_singleton_prime hv.ne_zero).mpr hv
  let : J.IsPrime := hJ
  let q := Ideal.Quotient.mk J
  let : IsNoetherianRing (R ⧸ J) := isNoetherianRing_of_surjective R _ q Ideal.Quotient.mk_surjective
  let K := I.map q
  have hJle : J≤I := Ideal.span_le.mpr (fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hvi)
  have hK : K≠⊤ := by
    intro ht
    have H := congrArg (Ideal.comap q) ht
    rw [Ideal.comap_top,Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective] at H
    have H' : RingHom.ker q ≤ I := by
      simpa only [q,Ideal.mk_ker] using hJle
    exact hI ((sup_eq_left.mpr H').symm.trans H)
  have ht (n : ℕ) : q a ∈ K^n := by
    obtain ⟨t,ht⟩ := h n
    have HH := Ideal.mem_map_of_mem q ht
    have hqv : q v=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton v))
    rw [Ideal.map_pow,map_sub,map_mul,hqv,zero_mul,sub_zero] at HH
    exact HH
  have ha : q a ∈ ⨅ n : ℕ, K^n := Ideal.mem_iInf.mpr ht
  rw [Ideal.iInf_pow_eq_bot_of_isDomain K hK,Ideal.mem_bot] at ha
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)

#print axioms dvd_of_approx_mod_powers
end KiwiLean.P3a
