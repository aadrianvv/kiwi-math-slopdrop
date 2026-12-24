import GroupedRayIsolation
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

set_option maxHeartbeats 2500000 in
/-- Clear the pole at one in each primitive direction separately, then
reduce each direction's integral fraction. The product of the reduced
denominator values is exactly the number of weights. -/
theorem finite_raySeries_reduced_directions {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Finset ℕ) (w : ι→ℕ)
    (E : MvPowerSeries S ℤ) (P : MvPolynomial S ℤ)
    (hE : (weightMvPolynomial S w:MvPowerSeries S ℤ)*E=P)
    (hP : MvPolynomial.eval (fun _ => (1:ℤ)) P= -1)
    (U : Finset (S→₀ℕ)) (m : ℕ) (hm : 0<m)
    (hU : ∀ u∈U,u≠0 ∧ Finset.univ.gcd (fun i => u i)=1)
    (E₀ : MvPolynomial S ℤ) (G : (S→₀ℕ)→MvPowerSeries S ℤ)
    (N : (S→₀ℕ)→MvPolynomial S ℤ)
    (hs : E=(E₀:MvPowerSeries S ℤ)+∑ u∈U,G u)
    (hG : ∀ u∈U,(rayBinomial (m • u):MvPowerSeries S ℤ)*G u=N u) :
    ∃ (d n : (S→₀ℕ)→MvPolynomial S ℤ),
      (∀ u∈U, (d u:MvPowerSeries S ℤ)*G u=n u ∧
        d u∣rayGeometricPoly u m ∧ 0<MvPolynomial.eval (fun _ => (1:ℤ)) (d u)) ∧
      (∏ u∈U,MvPolynomial.eval (fun _ => (1:ℤ)) (d u))=(Fintype.card ι:ℤ) ∧
      (∏ u∈U,d u)∣weightMvPolynomial S w := by
  classical
  let _ : GCDMonoid (MvPolynomial S ℤ) := UniqueFactorizationMonoid.toGCDMonoid _
  let W := weightMvPolynomial S w
  let D := fun u : S→₀ℕ => rayBinomial (m • u)
  have he : W*(E₀*(∏ k∈U,D k)+(∑ j∈U,N j*(∏ k∈U.erase j,D k)))=P*(∏ k∈U,D k) := by
    apply clear_grouped_series_denominators U W P E₀ N D G hG
    simpa only [←hs,W] using hE
  have he' : W*(∑ j∈U,N j*(∏ k∈U.erase j,D k))=
      (P-W*E₀)*(∏ k∈U,D k) := by
    linear_combination he
  have H (u : U) : ∃ n : MvPolynomial S ℤ,
      (rayGeometricPoly u.1 m : MvPowerSeries S ℤ)*G u.1=n := by
    obtain ⟨r,hr⟩ := Finsupp.support_nonempty_iff.mpr (hU _ u.2).1
    have hrp := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
    have hdiff : ∀ j∈U,j≠u.1 → directionProjectionRing u.1 r (D j)≠0 :=
      fun j hj hj' => direction_projection_other_binomial u.1 j r hrp m hm
        (hU _ u.2).1 (hU _ u.2).2 (hU j hj).2 hj'.symm
    obtain ⟨n,hn,hN,_⟩ := projected_group_regular_at_one U u.1 u.2 id r hrp (hU _ u.2).2 m
      W (P-W*E₀) N D rfl (directionProjection_weight_nonzero S w u.1 r) hdiff he'
    dsimp only [id] at hn hN
    have hrn := hG u.1 u.2
    change (D u.1:MvPowerSeries S ℤ)*G u.1=N u.1 at hrn
    rw [hN,hn,MvPolynomial.coe_mul,MvPolynomial.coe_mul,mul_assoc] at hrn
    have hnon : (rayBinomial u.1:MvPowerSeries S ℤ)≠0 := by
      intro hzero
      have he := MvPolynomial.coe_injective S ℤ (hzero.trans MvPolynomial.coe_zero.symm)
      have hh := congrArg (MvPolynomial.constantCoeff : MvPolynomial S ℤ →+* ℤ) he
      simp [rayBinomial,MvPolynomial.constantCoeff_monomial,(hU _ u.2).1] at hh
    exact ⟨n,mul_left_cancel₀ hnon hrn⟩
  have H' (u : U) : ∃ d n : MvPolynomial S ℤ, d∣rayGeometricPoly u.1 m ∧
      0<MvPolynomial.eval (fun _ => (1:ℤ)) d ∧ IsRelPrime d n ∧
      (d:MvPowerSeries S ℤ)*G u.1=n := by
    obtain ⟨n,hn⟩ := H u
    exact reduce_ray_fraction (rayGeometricPoly u.1 m) n (G u.1)
      (by rw [rayGeometricPoly_eval_one]; exact_mod_cast hm.ne') hn
  choose d n hdiv hd hrel hn using H'
  let d' : (S→₀ℕ)→MvPolynomial S ℤ := fun u => if h : u∈U then d ⟨u,h⟩ else 1
  let n' : (S→₀ℕ)→MvPolynomial S ℤ := fun u => if h : u∈U then n ⟨u,h⟩ else 0
  have hD (u : S→₀ℕ) (hu : u∈U) : d' u∣rayGeometricPoly u m :=
    by simpa [d',hu] using hdiv ⟨u,hu⟩
  have hDP (u : S→₀ℕ) (hu : u∈U) : 0<MvPolynomial.eval (fun _ => (1:ℤ)) (d' u) :=
    by simpa [d',hu] using hd ⟨u,hu⟩
  have hRN (u : S→₀ℕ) (hu : u∈U) : IsRelPrime (d' u) (n' u) :=
    by simpa [d',n',hu] using hrel ⟨u,hu⟩
  have hWG (u : S→₀ℕ) (hu : u∈U) : (d' u:MvPowerSeries S ℤ)*G u=n' u :=
    by simpa [d',n',hu] using hn ⟨u,hu⟩
  have hcop (u : S→₀ℕ) (hu : u∈U) (v : S→₀ℕ) (hv : v∈U) (hne : u≠v) :
      IsRelPrime (d' u) (d' v) := by
    obtain ⟨i,j,hij⟩ := primitive_directions_ne_nonparallel u v
      (hU _ hu).1 (hU _ hu).2 (hU _ hv).2 hne
    have hsm (u : S→₀ℕ) (h : u≠0) : m • u≠0 := by
      obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr h
      intro hz
      have H := DFunLike.congr_fun hz i
      exact (Nat.mul_ne_zero hm.ne' (Finsupp.mem_support_iff.mp hi)) (by
        simpa [Finsupp.smul_apply] using H)
    have hR := rayBinomials_relPrime_of_nonparallel (m • u) (m • v)
      (hsm u (hU _ hu).1) (hsm v (hU _ hv).1) i j (step_direction_ne_nonparallel u v m hm i j hij)
    have H (u : S→₀ℕ) (hu : u∈U) : d' u∣rayBinomial (m • u) := by
      rw [rayBinomial_factor_geometric]
      exact dvd_mul_of_dvd_left (hD u hu) _
    exact fun _ a b => hR (a.trans (H u hu)) (b.trans (H v hv))
  have hr : W*(E₀*(∏ k∈U,d' k)+(∑ j∈U,n' j*(∏ k∈U.erase j,d' k)))=P*(∏ k∈U,d' k) := by
    apply clear_grouped_series_denominators U W P E₀ n' d' G hWG
    simpa only [←hs,W] using hE
  have hV : 0<MvPolynomial.eval (fun _ => (1:ℤ)) W := by
    dsimp only [W]
    rw [weightMvPolynomial_eval_one]
    positivity
  have H := weight_eval_is_product_reduced_direction_denominators U W P E₀ n' d'
    (MvPolynomial.eval (fun _ => (1:ℤ))) hV hP hDP hcop hRN hr
  change MvPolynomial.eval (fun _ => (1:ℤ)) (weightMvPolynomial S w)=_ at H
  rw [weightMvPolynomial_eval_one] at H
  exact ⟨d',n',fun u hu => ⟨hWG u hu,hD u hu,hDP u hu⟩,H.symm,
    reduced_direction_denominators_dvd W P E₀ n' d' hcop hRN hr⟩

#print axioms finite_raySeries_reduced_directions
end KiwiLean.P3a
