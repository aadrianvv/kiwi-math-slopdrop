import OrthantActiveSeparation
import OrthantDominantAxis
import PrimitiveDirectionProfiles
import DirectionalMassTotal
import AxisPhaseTools

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical
set_option maxHeartbeats 1800000

theorem directional_eval_lt_total_if_two {ι : Type*}
    (U : Finset ι) (D : ι → ℕ) (hD : ∀ u ∈ U, 0 < D u)
    (h2 : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ 1 < D a ∧ 1 < D b) :
    ∀ u ∈ U, D u < ∏ v ∈ U, D v := by
  classical
  obtain ⟨a,ha,b,hb,hab,ha1,hb1⟩ := h2
  intro u hu
  obtain ⟨v,hv,hvu,hv1⟩ : ∃ v ∈ U, v ≠ u ∧ 1 < D v := by
    by_cases h : a = u
    · exact ⟨b,hb,fun h' => hab (h.trans h'.symm),hb1⟩
    · exact ⟨a,ha,h,ha1⟩
  have hp : 0 < ∏ j ∈ U.erase u, D j :=
    Finset.prod_pos (fun j hj => hD j (Finset.mem_of_mem_erase hj))
  have hd : D v ∣ ∏ j ∈ U.erase u,D j := Finset.dvd_prod_of_mem D (Finset.mem_erase.mpr ⟨hvu,hv⟩)
  have ho : 1 < ∏ j ∈ U.erase u, D j := hv1.trans_le (Nat.le_of_dvd hp hd)
  rw [←Finset.mul_prod_erase _ _ hu]
  simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left ho (hD u hu)

/-- The publicly stated orthant argument: a single ray direction must carry
every nonunit denominator. No bound on the number of primes is imposed. -/
theorem directional_mass_has_at_most_one_nonunit {σ : Type*} [Fintype σ]
    (U : Finset (σ→₀ℕ)) (m d : ℕ) (hm : 0 < m) (hd : 1 < d)
    (E₀ : MvPolynomial σ ℤ)
    (P D Q : (σ→₀ℕ) → MvPolynomial σ ℤ)
    (G : (σ→₀ℕ) → MvPowerSeries σ ℤ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ Finset.univ.gcd (fun i => u i)=1)
    (hPG : ∀ u ∈ U, ∀ i, 0 < u i → directionProjectionRing u i (P u)=0 ∧
        G u=∑ a ∈ (P u).support, weightedEulerRay a (m • u) ((P u).coeff a))
    (hDen : ∀ u ∈ U, (D u:MvPowerSeries σ ℤ)*G u=Q u ∧
      D u∣rayGeometricPoly u m ∧ 0 < MvPolynomial.eval (fun _ => (1:ℤ)) (D u))
    (hprod : (∏ u ∈ U, MvPolynomial.eval (fun _ => (1:ℤ)) (D u)) = (d:ℤ))
    (h0 : (polynomialOrthantTail (0:σ→ℕ) E₀ : ℚ) +
      (∑ u ∈ U, directionalOrthantTail m u (P u) 0) = -(1/(d:ℚ)))
    (hLB : ∀ x, -(1/(d:ℚ)) ≤ (polynomialOrthantTail x E₀ : ℚ) +
      (∑ u ∈ U, directionalOrthantTail m u (P u) x)) :
    ¬ ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧
      1 < MvPolynomial.eval (fun _ => (1:ℤ)) (D u) ∧
      1 < MvPolynomial.eval (fun _ => (1:ℤ)) (D v) := by
  classical
  intro htwo
  let V (u : σ→₀ℕ) := MvPolynomial.eval (fun _ => (1:ℤ)) (D u)
  let Vn (u : σ→₀ℕ) := (V u).toNat
  have hV (u : σ→₀ℕ) (hu : u ∈ U) : 0 < V u := (hDen u hu).2.2
  have hcv (u : σ→₀ℕ) (hu : u ∈ U) : (Vn u : ℤ) = V u :=
    Int.toNat_of_nonneg (hV u hu).le
  have hp' : (∏ u ∈ U, Vn u) = d := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Finset.prod_congr rfl hcv]
    exact hprod
  have hlt : ∀ u ∈ U, V u < (d:ℤ) := by
    have H := directional_eval_lt_total_if_two U Vn
      (fun u hu => by have h := hV u hu; rw [←hcv u hu] at h; exact_mod_cast h)
      (by
        obtain ⟨u,hu,v,hv,hne,h1,h2⟩ := htwo
        change 1 < V u at h1
        change 1 < V v at h2
        rw [←hcv u hu] at h1
        rw [←hcv v hv] at h2
        exact ⟨u,hu,v,hv,hne,by exact_mod_cast h1,by exact_mod_cast h2⟩)
    intro u hu
    have hh := H u hu
    rw [hp'] at hh
    rw [←hcv u hu]
    exact_mod_cast hh
  let F (u : σ→₀ℕ) := directionalOrthantTail m u (P u)
  have hnon : ∃ u ∈ U, ¬ ∃ Z : ℤ, F u 0 = (Z:ℚ) := by
    by_contra! h
    let C (u : σ→₀ℕ) := if hu : u ∈ U then Classical.choose (h u hu) else 0
    have HC (u : σ→₀ℕ) (hu : u ∈ U) : F u 0 = (C u:ℚ) := by
      rw [show C u = Classical.choose (h u hu) from dite_eq_left hu]
      exact Classical.choose_spec (h u hu)
    have H := h0
    change (polynomialOrthantTail (0:σ→ℕ) E₀ : ℚ)+(∑ u ∈ U,F u 0) = _ at H
    rw [Finset.sum_congr rfl HC,←Int.cast_sum,←Int.cast_add] at H
    let Z := polynomialOrthantTail (0:σ→ℕ) E₀ + ∑ u ∈ U,C u
    change (Z:ℚ) = -(1/(d:ℚ)) at H
    have hdQ : (1:ℚ) < d := by exact_mod_cast hd
    have hZ1 : (-1:ℚ) < Z := by
      rw [H]
      have h := (div_lt_one (by linarith : (0:ℚ)<d)).mpr hdQ
      linarith
    have hZ2 : (Z:ℚ) < 0 := by
      rw [H]
      exact neg_neg_of_pos (div_pos (by norm_num) (by linarith))
    have h1 : (-1:ℤ) < Z := by exact_mod_cast hZ1
    have h2 : Z < 0 := by exact_mod_cast hZ2
    omega
  obtain ⟨v,hv,hnon⟩ := hnon
  obtain ⟨r,hr⟩ := Finsupp.support_nonempty_iff.mpr (hU v hv).1
  have hr' : 0 < v r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
  let off := ((U.biUnion (fun u => (P u).support)).sup (fun a => Finset.univ.sup (fun j => a j)))
  let A := max off (E₀.support.sup (fun a => a r))
  let T := A+1
  have haveA (u : σ→₀ℕ) (hu : u ∈ U) (a : σ→₀ℕ) (ha : a ∈ (P u).support) (i : σ) : a i ≤ A :=
    (Finset.le_sup (f := fun j => a j) (Finset.mem_univ i)).trans
      ((Finset.le_sup (f := fun a : σ→₀ℕ => Finset.univ.sup (fun j => a j))
        (Finset.mem_biUnion.mpr ⟨u,hu,ha⟩)).trans (le_max_left _ _))
  have hNot := orthant_active_separation U (fun u i => u i) r A T (by dsimp [T];omega)
    F (fun x => polynomialOrthantTail x E₀) (fun u i t => F u (orthantAxis i t))
    (by
      intro x hx
      simp only [Int.cast_eq_zero]
      apply polynomialOrthantTail_of_large_coordinate E₀ x r
      intro a ha
      have hh := (Finset.le_sup (f := fun a => a r) ha).trans (le_max_right off _)
      change A+1 ≤ x r at hx
      exact hh.trans_lt (by omega))
    (by
      intro u hu x j h0 hj
      unfold F directionalOrthantTail orthantRayPacketMass
      have hf : (P u).support.filter (fun a : σ→₀ℕ => rayAllowed (⇑a) (⇑(m • u)) x) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro a ha H
        have hbad := H j (by simp [Finsupp.smul_apply,h0])
        have hhi := haveA u hu a ha j
        omega
      rw [hf]
      simp)
    (fun u hu i hi x hx hgap =>
      directional_orthant_dominant_axis u m hm (P u) x i hi hx
        (fun a ha j hj => (hgap j hj).trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (haveA u hu a ha i) _))))
    (fun u i => m*u i)
    (fun _ _ _ hi => Nat.mul_pos hm hi)
    (by
      intro u hu i hi t ht M hdvd
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => F u (orthantAxis i (t+j)))]
      exact sum_block_zero_multiple (m*u i) (fun t => F u (orthantAxis i t)) T
        (fun t ht => axis_direction_tail_mean_zero u i hi m hm (P u) (hPG u hu i hi).1 t
          (fun a ha => (haveA u hu a ha i).trans ((Nat.le_succ A).trans ht))) M hdvd t ht)
    (-(1/(d:ℚ))) hLB
    (by
      intro u hu hui H
      obtain ⟨t,htt,ht⟩ := H
      let p := m*u r
      have hp : 0 < p := Nat.mul_pos hm hui
      have hz := axis_direction_tail_mean_zero u r hui m hm (P u) (hPG u hu r hui).1 t
        (fun a ha => (haveA u hu a ha r).trans ((Nat.le_succ A).trans htt))
      obtain ⟨j,hj,hneg⟩ := sum_zero_nontrivial_has_negative (Finset.range p)
        (fun j => F u (orthantAxis r (t+j))) hz
        ⟨0,Finset.mem_range.mpr hp,by simpa using ht⟩
      have h' := hDen u hu
      obtain ⟨Z,hZ⟩ := directional_orthant_tail_reduced_denominator u r hui
        (hU u hu).1 (hU u hu).2 m hm (P u) (D u) (Q u) (G u) (hPG u hu r hui).1
        (hPG u hu r hui).2 h'.1 h'.2.1 (hV u hu).ne' (orthantAxis r (t+j))
      change F u (orthantAxis r (t+j)) = (Z:ℚ)/(V u:ℚ) at hZ
      rw [hZ] at hneg
      have hbound := negative_integral_multiple_le_neg_inverse (V u) Z (hV u hu) hneg
      have hcmp : (V u:ℚ) < d := by exact_mod_cast hlt u hu
      have hpos : (0:ℚ) < V u := by exact_mod_cast hV u hu
      refine ⟨-(1/(V u:ℚ)),neg_lt_neg (one_div_lt_one_div_of_lt hpos hcmp),fun B => ?_⟩
      obtain ⟨s,hs,_,hss⟩ := periodic_nonzero_phase_arbitrarily_late p hp (fun t => F u (orthantAxis r t))
        T (fun t ht => axis_direction_tail_periodic u r hui m hm (P u) (hPG u hu r hui).1 t
          (fun a ha => (haveA u hu a ha r).trans ((Nat.le_succ A).trans ht)))
        (t+j) (htt.trans (Nat.le_add_right _ _)) B
      exact ⟨s,hs,by rw [hss,hZ];exact hbound⟩)
    (by
      intro i hi j hj he
      obtain ⟨hi,hri⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,hrj⟩ := Finset.mem_filter.mp hj
      exact primitive_normalized_direction_injective i j r hri hrj (hU i hi).2 (hU j hj).2 he)
  apply hNot
  refine ⟨v,hv,hr',T,le_rfl,?_⟩
  intro hh
  obtain ⟨Z,hZ⟩ := directional_axis_mass_diff_integer m hm v (P v) r hr' T
  apply hnon
  refine ⟨Z,?_⟩
  change F v (orthantAxis r T) = F v 0 - (Z:ℚ) at hZ
  rw [hh] at hZ
  linarith

#print axioms directional_mass_has_at_most_one_nonunit
end KiwiLean.P3a
