import SparseRootMultiplicity
import BinomialSliceCertificates

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

theorem stable_prime_divides_mann_binomial_axis (n : ℕ)
    (V : MvPolynomial (Option (Fin n)) ℤ) (hp : Prime V)
    (hc : IsUnit (MvPolynomial.constantCoeff V))
    (hV : ∀ z : Option (Fin n)→ℂ, (∀ i,‖z i‖<1) → MvPolynomial.eval₂ (algebraMap ℤ ℂ) z V≠0)
    (u : Option (Fin n)→₀ℕ) (hu : u∈V.support) (hun : 0<u none) :
    ∃ a∈V.support,∃ b∈V.support,a≠b ∧
      V ∣ (mannBinomial (mannExponent V.support.card) a b : MvPolynomial _ ℤ) := by
  classical
  by_contra! h
  let T := ((V.support.product V.support).filter fun ab => ab.1≠ab.2)
  let f := algebraMap ℤ ℚ
  let g := algebraMap ℚ ℂ
  let Vr := MvPolynomial.map f V
  let M := mannExponent V.support.card
  let Q (ab : (Option (Fin n)→₀ℕ) × (Option (Fin n)→₀ℕ)) : MvPolynomial _ ℤ :=
    mannBinomial M ab.1 ab.2
  have H (ab : {ab // ab∈T}) : ∃ J : MvPolynomial (Fin n) ℚ, J≠0 ∧
      ∀ (t : Fin n→ℂ) (z : ℂ),
        MvPolynomial.eval₂ g (fun o => o.elim z t) Vr=0 →
        MvPolynomial.eval₂ g (fun o => o.elim z t) (MvPolynomial.map f (Q ab.val))=0 →
        MvPolynomial.eval₂ g t J=0 := by
    obtain ⟨hab,hne⟩ := Finset.mem_filter.mp ab.property
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hp',hn'⟩ := integer_prime_rational_transport V (Q ab.val) hp hc
      (h ab.val.1 ha ab.val.2 hb hne)
    have hVr : Vr.coeff u≠0 := by
      change (MvPolynomial.map f V).coeff u≠0
      rw [MvPolynomial.coeff_map]
      exact fun he => MvPolynomial.mem_support_iff.mp hu
        ((FaithfulSMul.algebraMap_injective ℤ ℚ) (he.trans (map_zero _).symm))
    exact rank_axis_slice_certificate Vr _ hp'.irreducible hn' u hVr hun
  choose J hJ using H
  let L := ∑ a∈V.support,∑ i : Fin n,a (some i)
  obtain ⟨B,hBL,hB⟩ := finite_certificate_radix_above n L T.attach J
    (fun ab _ => (hJ ab).1)
  have hlo (a : Option (Fin n)→₀ℕ) (ha : a ∈ V.support) (i : Fin n) : a (some i)<B := by
    have H₁ : a (some i)≤∑ j : Fin n,a (some j) :=
      Finset.single_le_sum (f:=fun j : Fin n => a (some j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have H₂ : (∑ j : Fin n,a (some j))≤L :=
      Finset.single_le_sum (f:=fun a : Option (Fin n)→₀ℕ => ∑ j : Fin n,a (some j))
        (fun _ _ => Nat.zero_le _) ha
    omega
  let D (ab : {ab // ab∈T}) := (radixPolynomial n B (J ab)).map g
  have hD (ab : {ab // ab∈T}) (hab : ab∈T.attach) : D ab ≠ 0 := by
    have H := (Polynomial.map_injective g (FaithfulSMul.algebraMap_injective ℚ ℂ)).ne (hB ab hab)
    simpa [D] using H
  let C₀ := (∑ ab ∈ T.attach, (D ab).natDegree) * (V.support.card-1)
  let N := C₀+1+∑ a∈V.support,radixExponent n B (fun i => a (some i))
  have hN : C₀<N := by dsimp [N]; omega
  have hhi (a : Option (Fin n)→₀ℕ) (ha : a ∈ V.support) :
      radixExponent n B (fun i => a (some i))<N := by
    have H := Finset.single_le_sum (f:=fun a : Option (Fin n)→₀ℕ =>
      radixExponent n B (fun i => a (some i))) (fun _ _ => Nat.zero_le _) ha
    dsimp [N]
    omega
  let w (i : Option (Fin n)) := i.elim N (fun j => B^j.val)
  have hw (i : Option (Fin n)) : 0<w i := by
    cases i with
    | none => change 0<N; omega
    | some j => exact pow_pos (by omega) _
  let Pc := (monomialSlice w V).map (algebraMap ℤ ℂ)
  have hVeq : (MvPolynomial.map (algebraMap ℤ ℂ) V).support=V.support :=
    MvPolynomial.support_map_of_injective _ (FaithfulSMul.algebraMap_injective ℤ ℂ)
  have hdeg : N≤Pc.natDegree := by
    dsimp only [Pc]
    rw [monomialSlice_map]
    exact option_monomialSlice_degree_growth n B N (by omega) (by omega) _
      (by rw [hVeq]; exact hlo) (by rw [hVeq]; exact hhi) u (by rwa [hVeq]) hun
  have hPc : Pc≠0 := by intro e; rw [e,natDegree_zero] at hdeg; omega
  have hcard : Pc.support.card≤V.support.card := by
    dsimp only [Pc]
    rw [support_map_of_injective _ (FaithfulSMul.algebraMap_injective ℤ ℂ)]
    exact monomialSlice_support_card_le w V
  have hcomp : g.comp f=algebraMap ℤ ℂ := by ext x; simp [f,g]
  have hcv (P : MvPolynomial (Option (Fin n)) ℤ) (z : ℂ) :
      MvPolynomial.eval₂ g (fun o => o.elim (z^N) (fun j => z^(B^j.val))) (MvPolynomial.map f P)
      = (monomialSlice w P).eval₂ (algebraMap ℤ ℂ) z := by
    rw [monomialSlice_eval₂,MvPolynomial.eval₂_map,hcomp]
    congr 1
    funext j
    cases j <;> rfl
  have Hcover (z : ℂ) (hz : z∈Pc.roots) :
      z≠0 ∧ ∃ ab∈T.attach,(D ab).IsRoot z := by
    have hz' := (stable_integer_monomial_slice_unit_roots V hc hV w hw).2 z hz
    refine ⟨fun e => by rw [e,norm_zero] at hz'; norm_num at hz',?_⟩
    obtain ⟨a,ha,b,hb,hne,hq⟩ :=
      stable_monomial_slice_root_has_mann_binomial V hc hV w hw z hz
    have hab : (a,b)∈T := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hne⟩
    let ab : {ab // ab∈T} := ⟨(a,b),hab⟩
    refine ⟨ab,Finset.mem_attach _ _,?_⟩
    have hvz : (monomialSlice w V).eval₂ (algebraMap ℤ ℂ) z=0 := by
      rw [←eval_map]
      exact (mem_roots hPc).mp hz
    have H := (hJ ab).2 (fun j => z^(B^j.val)) (z^N)
      ((hcv V z).trans hvz) ((hcv (Q ab.val) z).trans hq)
    change ((radixPolynomial n B (J ab)).map g).eval z=0
    rw [eval_map,show radixPolynomial n B (J ab) =
      monomialSlice (fun j : Fin n => B^j.val) (J ab) from rfl,monomialSlice_eval₂]
    exact H
  have HH := natDegree_le_finite_certificate_cover Pc hPc T.attach D hD Hcover
  have Hle : Pc.natDegree≤C₀ :=
    HH.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hcard 1))
  omega

#print axioms stable_prime_divides_mann_binomial_axis
end KiwiLean.P3a
