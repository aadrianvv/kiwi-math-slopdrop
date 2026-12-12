import RationalPrimeTransport
import ExactPolydiscEuler
namespace KiwiLean.P3a
open MvPolynomial
open scoped Topology

/-- An integral prime polynomial of unit constant term whose zeros on
an open complex domain are shared with an integer polynomial divides it,
unless it is zero-free there. -/
theorem integer_prime_root_sharing_zero_free {σ : Type*} [Fintype σ]
    (P Q : MvPolynomial σ ℤ) (hp : Prime P) (hu : IsUnit (constantCoeff P))
    (hnd : ¬P∣Q) (U : Set (σ→ℂ)) (hU : IsOpen U)
    (hshared : ∀ x∈U, MvPolynomial.eval₂ (algebraMap ℤ ℂ) x P=0 →
      MvPolynomial.eval₂ (algebraMap ℤ ℂ) x Q=0) :
    ∀ x∈U, MvPolynomial.eval₂ (algebraMap ℤ ℂ) x P≠0 := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · let : IsEmpty σ := hσ
    rw [P.eq_C_of_isEmpty] at hp
    exact (hp.not_isUnit (IsUnit.map C hu)).elim
  · let : Nonempty σ := hσ
    let i : σ := Classical.choice hσ
    let τ := {j : σ // j≠i}
    let G : Option τ ≃ σ := Equiv.optionSubtypeNe i
    let F (z : Option τ→ℂ) (i : σ) := z (G.symm i)
    have hF : Continuous F := continuous_pi fun i => continuous_apply _
    let Pr := map (algebraMap ℤ ℚ) P
    let Qr := map (algebraMap ℤ ℚ) Q
    let L := renameEquiv ℚ G.symm
    obtain ⟨hp',hnd'⟩ := integer_prime_rational_transport P Q hp hu hnd
    have hL : Irreducible (L Pr) := hp'.irreducible.map L
    have hLnd : ¬L Pr∣L Qr := fun h =>
      hnd' (by simpa only [AlgEquiv.symm_apply_apply] using map_dvd L.symm h)
    have he (P : MvPolynomial σ ℤ) (z : Option τ→ℂ) :
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) z (L (map (algebraMap ℤ ℚ) P)) =
          MvPolynomial.eval₂ (algebraMap ℤ ℂ) (F z) P := by
      rw [show L (map (algebraMap ℤ ℚ) P) = rename G.symm (map (algebraMap ℤ ℚ) P) from rfl,
        eval₂_rename,MvPolynomial.eval₂_map,←IsScalarTower.algebraMap_eq]
      rfl
    have hlocal (z : Option τ→ℂ) (hz : z∈F ⁻¹' U)
        (hpz : MvPolynomial.eval₂ (algebraMap ℚ ℂ) z (L Pr)=0) :
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) z (L Qr)=0 := by
      exact (he Q z).trans (hshared (F z) hz ((he P z).symm.trans hpz))
    intro x hx hr
    let z (o : Option τ) := x (G o)
    have hz : F z=x := funext fun _ => by simp [F,z]
    have hzero := rational_prime_open_domain_zero_free (L Pr) (L Qr) hL hLnd
      (F ⁻¹' U) (hU.preimage hF) hlocal z (show F z ∈ U from hz.symm ▸ hx)
    apply hzero
    rw [show L Pr = L (map (algebraMap ℤ ℚ) P) from rfl,he,hz]
    exact hr

/-- A prime factor of a polynomial denominator in lowest terms is zero-free
on the entire open unit polydisc whenever the integral formal quotient has
bounded coefficients. -/
theorem bounded_formal_denominator_prime_zero_free {σ : Type*} [Fintype σ]
    (D Q P : MvPolynomial σ ℤ) (F : MvPowerSeries σ ℤ) (M : ℝ)
    (hM : ∀ a, ‖((MvPowerSeries.coeff a F:ℤ):ℂ)‖≤M)
    (h : (D : MvPowerSeries σ ℤ)*F=Q)
    (hp : Prime P) (hd : P∣D) (hn : ¬P∣Q) :
    ∀ z : σ→ℂ, (∀ i,‖z i‖<1) → MvPolynomial.eval₂ (algebraMap ℤ ℂ) z P≠0 := by
  classical
  have hu := reduced_formal_denominator_prime_constant_unit D Q P F h hp hd hn
  let U : Set (σ→ℂ) := {z | ∀ i,‖z i‖<1}
  have hU : IsOpen U := by
    rw [show U = ⋂ i, (fun z : σ→ℂ => z i) ⁻¹' Metric.ball 0 1 by
      ext z; simp [U,Metric.mem_ball,dist_zero_right]]
    exact isOpen_iInter_of_finite (fun i => Metric.isOpen_ball.preimage (continuous_apply i))
  refine integer_prime_root_sharing_zero_free P Q hp hu hn U hU ?_
  intro z hz hP
  obtain ⟨D',hD⟩ := hd
  have H := bounded_MvSeries_polydisc_identity D Q F M hM h z hz
  rw [hD,MvPolynomial.eval₂_mul,hP,zero_mul,zero_mul] at H
  exact H.symm

#print axioms bounded_formal_denominator_prime_zero_free
end KiwiLean.P3a
