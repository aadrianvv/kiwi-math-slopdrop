import ExactEulerDirectionalNormalForm
import BalancedDirectionOrthant
import OrthantMassIdentifiesRadial

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

noncomputable def directionalOrthantTail {σ : Type*} [Fintype σ]
    (m : ℕ) (u : σ→₀ℕ) (P : MvPolynomial σ ℤ) (x : σ→ℕ) : ℚ :=
  orthantRayPacketMass P.support (fun a : σ→₀ℕ => (⇑a)) (⇑(m • u)) x P.coeff

theorem grouped_orthant_mass_stable {σ : Type*} [Fintype σ]
    (E : MvPowerSeries σ ℤ) (E₀ : MvPolynomial σ ℤ)
    (U : Finset (σ→₀ℕ)) (m : ℕ) (hm : 0<m)
    (G : (σ→₀ℕ)→MvPowerSeries σ ℤ) (P : (σ→₀ℕ)→MvPolynomial σ ℤ)
    (hU : ∀ u∈U,u≠0)
    (hG : ∀ u∈U,∀ r : σ, 0<u r → directionProjectionRing u r (P u)=0 ∧
        G u=∑ a∈(P u).support,weightedEulerRay a (m • u) ((P u).coeff a))
    (hE : E=(E₀:MvPowerSeries σ ℤ)+∑ u∈U,G u) :
    ∃ p : ℕ, 0<p ∧ ∀ x,StableBlockAverage p (orthantGradeSum (latticeCoeff E) x)
      ((polynomialOrthantTail x E₀:ℚ)+∑ u∈U,directionalOrthantTail m u (P u) x) := by
  classical
  let D (u : σ→₀ℕ) := latticeGrade (⇑(m • u))
  let p := ∏ u∈U,D u
  have H (u : σ→₀ℕ) (hu : u∈U) : ∃ r : σ,0<u r := by
    obtain ⟨r,hr⟩ := Finsupp.support_nonempty_iff.mpr (hU u hu)
    exact ⟨r,Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)⟩
  have hD (u : σ→₀ℕ) (hu : u∈U) : 0<D u := by
    obtain ⟨r,hr⟩ := H u hu
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨r,Finset.mem_univ _,by simpa only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] using Nat.mul_pos hm hr⟩
  refine ⟨p,Finset.prod_pos hD,fun x => ?_⟩
  have HD (u : σ→₀ℕ) (hu : u∈U) :
      StableBlockAverage p (orthantGradeSum (latticeCoeff (G u)) x)
        (directionalOrthantTail m u (P u) x) := by
    obtain ⟨r,hr⟩ := H u hu
    have H := hG u hu r hr
    exact (directional_orthant_packet_average u r hr m hm (P u) H.1 (G u) H.2 x).widen _
      (Finset.dvd_prod_of_mem D hu)
  have he : latticeCoeff E = fun y =>
      latticeCoeff (E₀:MvPowerSeries σ ℤ) y+∑ u∈U,latticeCoeff (G u) y := by
    funext y
    rw [hE]
    simp only [latticeCoeff,map_add,map_sum]
  have hsum := StableBlockAverage.sum U (fun u => orthantGradeSum (latticeCoeff (G u)) x)
    (fun u => directionalOrthantTail m u (P u) x) HD
  apply ((orthantGradeAverage_polynomial E₀ x p).add hsum).of_eventually_eq
  exact ⟨0,fun t _ => by rw [he,orthantGradeSum_add,orthantGradeSum_sum]⟩

theorem grouped_orthant_mass_lower_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Finset ℕ) (w : ι→ℕ) (E : MvPowerSeries S ℤ) (Q E₀ : MvPolynomial S ℤ)
    (U : Finset (S→₀ℕ)) (m : ℕ) (hm : 0<m)
    (G : (S→₀ℕ)→MvPowerSeries S ℤ) (P : (S→₀ℕ)→MvPolynomial S ℤ)
    (hU : ∀ u∈U,u≠0)
    (hG : ∀ u∈U,∀ r : S, 0<u r → directionProjectionRing u r (P u)=0 ∧
        G u=∑ a∈(P u).support,weightedEulerRay a (m • u) ((P u).coeff a))
    (hE : E=(E₀:MvPowerSeries S ℤ)+∑ u∈U,G u)
    (hQ : (weightMvPolynomial S w : MvPowerSeries S ℤ) * E=Q)
    (hf : ∃ f : (S→ℕ)→ℝ, (∀ v, -((Fintype.card ι : ℝ)⁻¹)≤f v) ∧
        ∀ v, (∑ i,f (v-valuationVector S (w i))) = (polynomialOrthantTail v Q:ℝ)) :
    ∀ x, -((Fintype.card ι : ℝ)⁻¹)≤
      (((polynomialOrthantTail x E₀:ℚ)+∑ u∈U,directionalOrthantTail m u (P u) x : ℚ):ℝ) := by
  obtain ⟨p,hp,hT⟩ := grouped_orthant_mass_stable E E₀ U m hm G P hU hG hE
  obtain ⟨f,hf,hEq⟩ := hf
  let T (x : S→ℕ) := (polynomialOrthantTail x E₀:ℚ)+∑ u∈U,directionalOrthantTail m u (P u) x
  have H := orthant_mass_solves_clipped_equation S w E Q hQ p hp T hT
  intro x
  change _ ≤ (T x:ℝ)
  rw [orthant_mass_eq_radial S w Q f T hEq H x]
  exact hf x

#print axioms grouped_orthant_mass_lower_bound
end KiwiLean.P3a
