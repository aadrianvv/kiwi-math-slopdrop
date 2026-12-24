import DirectionalMassTotal
import RadialEventualTiling

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

theorem radial_nat_of_integer_drop {σ : Type*} [Fintype σ]
    (T : (σ→ℕ) → ℚ) (u : σ→₀ℕ) (d : ℕ)
    (h0 : T 0 = -(1/(d:ℚ))) (hlo : ∀ x, -(1/(d:ℚ)) ≤ T x)
    (hint : ∀ j : ℕ, ∃ Z : ℤ, T (j • (⇑u : σ→ℕ)) - T 0 = (Z:ℚ)) :
    ∃ g : ℕ → ℕ, g 0 = 0 ∧ ∀ j, (g j : ℚ) = T (j • (⇑u : σ→ℕ)) + 1/(d:ℚ) := by
  classical
  let z (j : ℕ) := Classical.choose (hint j)
  have hz (j : ℕ) : T (j • (⇑u : σ→ℕ)) - T 0 = (z j:ℚ) := Classical.choose_spec (hint j)
  have hzp (j : ℕ) : 0 ≤ z j := by
    have H := hlo (j • (⇑u : σ→ℕ))
    rw [←h0] at H
    exact_mod_cast ((hz j).symm ▸ sub_nonneg.mpr H : (0:ℚ) ≤ z j)
  let g (j : ℕ) := (z j).toNat
  have hg (j : ℕ) : (g j : ℚ) = (z j:ℚ) := by exact_mod_cast Int.toNat_of_nonneg (hzp j)
  refine ⟨g, ?_, fun j => ?_⟩
  · have H := hz 0
    rw [zero_nsmul,sub_self] at H
    have Hg := hg 0
    rw [←H] at Hg
    exact_mod_cast Hg
  · rw [hg,←hz,h0,sub_neg_eq_add]

theorem directional_line_mass_integer_shift {σ : Type*} [Fintype σ]
    (U : Finset (σ→₀ℕ)) (u : σ→₀ℕ) (_hu : u ∈ U) (m : ℕ) (hm : 0<m)
    (E₀ : MvPolynomial σ ℤ)
    (P D Q : (σ→₀ℕ) → MvPolynomial σ ℤ) (G : (σ→₀ℕ) → MvPowerSeries σ ℤ)
    (hU : ∀ v ∈ U, v ≠ 0 ∧ Finset.univ.gcd (fun i => v i)=1)
    (hPG : ∀ v ∈ U, ∀ i, 0 < v i → directionProjectionRing v i (P v)=0 ∧
        G v=∑ a ∈ (P v).support, weightedEulerRay a (m • v) ((P v).coeff a))
    (hDen : ∀ v ∈ U, (D v:MvPowerSeries σ ℤ)*G v=Q v ∧
      D v∣rayGeometricPoly v m ∧ 0 < MvPolynomial.eval (fun _ => (1:ℤ)) (D v))
    (hOne : ∀ v ∈ U, v ≠ u → MvPolynomial.eval (fun _ => (1:ℤ)) (D v) = 1)
    (j : ℕ) :
    let T (x : σ→ℕ) := (polynomialOrthantTail x E₀ : ℚ) + ∑ v ∈ U,directionalOrthantTail m v (P v) x
    ∃ Z : ℤ, T (j • (⇑u : σ→ℕ)) - T 0 = (Z:ℚ) := by
  classical
  let x : σ→ℕ := j • (⇑u : σ→ℕ)
  let F (v : σ→₀ℕ) := directionalOrthantTail m v (P v)
  have Hp (v : σ→₀ℕ) (hv : v ∈ U) : ∃ r : σ, 0<v r := by
    obtain ⟨r,hr⟩ := Finsupp.support_nonempty_iff.mpr (hU v hv).1
    exact ⟨r,Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)⟩
  have H (v : σ→₀ℕ) (hv : v ∈ U) : ∃ Z : ℤ, F v x - F v 0 = (Z:ℚ) := by
    obtain ⟨r,hr⟩ := Hp v hv
    by_cases h : v = u
    · subst v
      let V : σ→ℕ := ⇑(m • u)
      have hva : 0 < V r := Nat.mul_pos hm hr
      have hV : 0 < latticeGrade V := hva.trans_le
        (Finset.single_le_sum (fun p _ => Nat.zero_le (V p)) (Finset.mem_univ _))
      have hmask : orthantZeroMask V x = 0 := by
        funext i
        by_cases hi : u i=0
        · have hv0 : V i=0 := by simp [V,hi]
          simp [orthantZeroMask,hv0,x,hi]
        · have hvn : V i≠0 := Nat.mul_ne_zero hm.ne' hi
          simp [orthantZeroMask,hvn]
      obtain ⟨Z,hZ⟩ := directional_tail_integer_drop (P u).support
        (fun a : σ→₀ℕ => ⇑a) V x (P u).coeff hV
      rw [hmask] at hZ
      have hZ' : F u x = F u 0 - (Z:ℚ) := hZ
      exact ⟨-Z,by rw [Int.cast_neg,hZ'];ring⟩
    · have hM (y : σ→ℕ) : ∃ Z : ℤ, F v y = (Z:ℚ) := by
        obtain ⟨Z,hZ⟩ := directional_orthant_tail_reduced_denominator v r hr
          (hU v hv).1 (hU v hv).2 m hm (P v) (D v) (Q v) (G v)
          (hPG v hv r hr).1 (hPG v hv r hr).2 (hDen v hv).1 (hDen v hv).2.1
          (hDen v hv).2.2.ne' y
        exact ⟨Z,by simpa only [hOne v hv h,Int.cast_one,div_one,F] using hZ⟩
      obtain ⟨A,hA⟩ := hM x
      obtain ⟨B,hB⟩ := hM 0
      exact ⟨A-B,by rw [hA,hB,Int.cast_sub]⟩
  let z (v : σ→₀ℕ) := if hv : v ∈ U then Classical.choose (H v hv) else 0
  have hz (v : σ→₀ℕ) (hv : v ∈ U) : F v x-F v 0=(z v:ℚ) := by
    rw [show z v=Classical.choose (H v hv) from dite_eq_left hv]
    exact Classical.choose_spec (H v hv)
  refine ⟨polynomialOrthantTail x E₀ - polynomialOrthantTail (0:σ→ℕ) E₀ + ∑ v∈U,z v,?_⟩
  change (polynomialOrthantTail x E₀:ℚ)+(∑ v∈U,F v x) -
    ((polynomialOrthantTail (0:σ→ℕ) E₀:ℚ)+(∑ v∈U,F v 0)) = _
  push_cast
  have HS : (∑ v ∈ U,F v x)-(∑ v∈U,F v 0) = ∑ v∈U,(z v:ℚ) := by
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hz
  linarith only [HS]

theorem radial_eventual_unit_from_lattice {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Finset ℕ) (u : S→₀ℕ) (r : S) (hr : 0<u r)
    (w k : ι→ℕ) (hV : ∀ i, valuationMonomial S (w i)=k i • u)
    (T : (S→ℕ)→ℚ) (Q : MvPolynomial S ℤ)
    (hT : ∀ x, (∑ i,T (x-valuationVector S (w i)))=(polynomialOrthantTail x Q:ℚ))
    (g : ℕ→ℕ) (hg : ∀ j, (g j:ℚ)=T (j • (⇑u : S→ℕ))+1/(Fintype.card ι:ℚ)) :
    ∃ A : ℕ, ∀ j≥A, (∑ i,g (j-k i))=1 := by
  classical
  let N := (Q.support.sup (fun a => a r))+1
  refine ⟨N,fun j hj => ?_⟩
  let x : S→ℕ := j • (⇑u : S→ℕ)
  have hTail : polynomialOrthantTail x Q=0 := by
    apply polynomialOrthantTail_of_large_coordinate Q x r
    intro a ha
    have h := Finset.le_sup (f:=fun a => a r) ha
    have hxr : j ≤ x r := Nat.le_mul_of_pos_right j hr
    change (Q.support.sup (fun a => a r))+1 ≤ j at hj
    omega
  have he (i : ι) : x-valuationVector S (w i)=(j-k i) • (⇑u : S→ℕ) := by
    funext p
    have h := DFunLike.congr_fun (hV i) p
    simp only [valuationMonomial_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] at h
    change j*u p - valuationVector S (w i) p = (j-k i)*u p
    rw [h,Nat.mul_sub_right_distrib]
  have H := hT x
  rw [hTail,Int.cast_zero] at H
  simp_rw [he] at H
  have hc : (Fintype.card ι:ℚ)≠0 := by positivity
  have HA : ((∑ i,g (j-k i) : ℕ):ℚ)=1 := by
    push_cast
    simp_rw [hg]
    rw [Finset.sum_add_distrib,H,zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  exact_mod_cast HA

#print axioms directional_line_mass_integer_shift
#print axioms radial_eventual_unit_from_lattice
end KiwiLean.P3a
